# Run the native AVX-512 benchmark on Compute Engine

Use this procedure to run one native benchmark job for a pull request or a
`main` push. See the [runner requirements](avx512-runner.md). In
[PR #97, attempt 2](https://github.com/takurot/Stark-Field-Gen/actions/runs/51610162282/attempts/2),
the Tokyo N2 VM passed the 95% throughput gate for all four presets.

## When this job runs

The [CI workflow](../../.github/workflows/ci.yml) runs on pull requests and
pushes to `main`, including documentation-only changes. Pushing to a feature
branch without an open PR does not trigger this workflow. Once the Lean
prerequisite succeeds, the native benchmark checks `SFG_AVX512_RUNNER`.
An unset variable fails the job. A label without an online matching runner
leaves the job queued.

## Prepare the project

Use a dedicated GCP project with billing linked and Compute Engine and IAP
enabled. Use a dedicated VPC subnet in `asia-northeast1`. Allow SSH to the
runner tag from the [IAP source range](https://docs.cloud.google.com/iap/docs/using-tcp-forwarding)
`35.235.240.0/20` only. The VM uses an ephemeral external IPv4 for outbound
access to GitHub and package servers. It has no GCP service account.

The project used for PR #97 already has the `sfg-ci-tokyo` subnet and the
`sfg-ci-runner` tag on its IAP firewall rule. The associated billing account
has a ¥2,000 monthly alerts-only budget. The VM's four-hour automatic deletion
limits its runtime. [Cloud Billing alerts](https://docs.cloud.google.com/billing/docs/how-to/budgets)

## Create and check the VM

Set `SFG_RUNNER_PROJECT` to the approved project ID before running these
commands in the same Bash session. Use authenticated `gcloud` and `gh`
accounts with access to the project and repository, respectively.

```bash
set -euo pipefail
project=${SFG_RUNNER_PROJECT:?Set the approved GCP project ID}
repo=takurot/Stark-Field-Gen
zone=asia-northeast1-b
vm="sfg-avx512-$(date -u +%y%m%d%H%M%S)"
label="$vm"
scratch=$(mktemp -d)
ssh_args=(--project="$project" --zone="$zone" --tunnel-through-iap
  --ssh-key-file="$scratch/iap-key" --ssh-key-expire-after=4h --quiet)

gcloud compute instances create "$vm" --project="$project" --zone="$zone" \
  --machine-type=n2-standard-4 --min-cpu-platform='Intel Ice Lake' \
  --image-family=ubuntu-2404-lts-amd64 --image-project=ubuntu-os-cloud \
  --subnet=sfg-ci-tokyo --tags=sfg-ci-runner \
  --boot-disk-type=pd-balanced --boot-disk-size=30GB --boot-disk-auto-delete \
  --no-service-account --no-scopes --metadata=block-project-ssh-keys=TRUE \
  --max-run-duration=4h --instance-termination-action=DELETE --quiet
```

Wait for the VM to boot. Verify the five flags on every assigned CPU before
preparing the runner. If SSH reports that IAP cannot find the instance
immediately after creation, wait briefly for the instance to propagate and
retry the same SSH command.

```bash
gcloud compute ssh "$vm" "${ssh_args[@]}" --command='bash -s' <<'REMOTE'
set -euo pipefail
test "$(uname -m)" = x86_64
for flag in avx512f avx512dq avx512bw avx512cd avx512vl; do
  awk -v flag="$flag" '
    /^flags[[:space:]]*:/ {
      cpus++
      for (i = 3; i <= NF; i++) {
        if ($i == flag) { supported++; break }
      }
    }
    END { exit !(cpus && cpus == supported) }
  ' /proc/cpuinfo
done
LC_ALL=C lscpu | awk -F: '/^Architecture:|^CPU\(s\):|^Model name:/ {print}'
sudo apt-get update -qq
sudo env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq \
  build-essential git curl jq python3 ca-certificates libicu74 libssl3t64 zlib1g
sudo useradd --create-home --shell /bin/bash sfg-runner
REMOTE
```

If the image's initial package update holds the apt lock, wait for it to
finish before retrying package installation.

## Install and register a single-job runner

Use the repository's current Linux x64 runner download and check its SHA-256
before extracting it. Install the Rust version pinned in
[`rust-toolchain.toml`](../../rust-toolchain.toml) in the unprivileged runner
account. The example uses the `1.99.0` toolchain from the verified run.

```bash
download=$(gh api "repos/$repo/actions/runners/downloads" |
  jq -cer 'first(.[] | select(.os == "linux" and .architecture == "x64"))')
url=$(jq -er '.download_url |
  select(test("^https://github\\.com/actions/runner/releases/download/v[0-9.]+/actions-runner-linux-x64-[0-9.]+\\.tar\\.gz$"))' <<<"$download")
sha=$(jq -er '.sha256_checksum | select(test("^[a-f0-9]{64}$"))' <<<"$download")

gcloud compute ssh "$vm" "${ssh_args[@]}" \
  --command="sudo -u sfg-runner -H bash -s -- '$url' '$sha'" <<'REMOTE'
set -euo pipefail
mkdir -p "$HOME/actions-runner"
cd "$HOME/actions-runner"
curl -fsSL --retry 3 -o runner.tar.gz "$1"
printf '%s  runner.tar.gz\n' "$2" | sha256sum --check
tar -xzf runner.tar.gz
unlink runner.tar.gz

rustup_url=https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init
curl -fsSL --retry 3 -o rustup-init "$rustup_url"
curl -fsSL --retry 3 -o rustup-init.sha256 "$rustup_url.sha256"
sha256sum --check rustup-init.sha256
chmod +x rustup-init
./rustup-init -y --no-modify-path --profile minimal --default-toolchain 1.99.0
unlink rustup-init
unlink rustup-init.sha256
REMOTE
```

Use GitHub's [just-in-time registration](https://docs.github.com/en/rest/actions/self-hosted-runners#create-configuration-for-a-just-in-time-runner-for-a-repository)
to create a runner that accepts one job and then deregisters itself. Pipe the
configuration directly to the VM. Keep it out of logs and instance metadata.

```bash
gh api -X POST "repos/$repo/actions/runners/generate-jitconfig" \
  -f name="$vm" -F runner_group_id=1 -f 'labels[]=linux' -f 'labels[]=x64' \
  -f "labels[]=$label" -f work_folder=_work |
  jq -er '.encoded_jit_config' |
  gcloud compute ssh "$vm" "${ssh_args[@]}" --command='
    read -r config &&
    sudo systemd-run --unit=sfg-actions-runner --uid=sfg-runner \
      --working-directory=/home/sfg-runner/actions-runner \
      --setenv=HOME=/home/sfg-runner \
      --setenv=PATH=/home/sfg-runner/.cargo/bin:/usr/local/bin:/usr/bin:/bin \
      /home/sfg-runner/actions-runner/run.sh --jitconfig "$config"'

gh api "repos/$repo/actions/runners" --jq \
  ".runners[] | select(.name == \"$vm\") | {name,status,busy,labels:[.labels[].name]}"
```

Confirm the runner is online with the intended label. Coordinate with other
operators if the repository already has an active benchmark or runner label.

## Run CI and verify the evidence

Set `SFG_CI_RUN_ID` to the failed **CI** run ID for the intended PR or
push commit. Check the revision before changing the repository variable.
Use the temporary label only if no other operator is using that variable.

```bash
run_id=${SFG_CI_RUN_ID:?Set the GitHub Actions CI run ID}
gh run view "$run_id" --repo "$repo" --json workflowName,event,headSha,status,conclusion
test "$(gh variable list --repo "$repo" --json name --jq \
  '[.[]|select(.name=="SFG_AVX512_RUNNER")]|length')" -eq 0
gh variable set SFG_AVX512_RUNNER --repo "$repo" --body "$label"
gh run rerun "$run_id" --repo "$repo" --failed
gh run watch "$run_id" --repo "$repo" --compact --exit-status
```

Check that the native job actually ran on the temporary runner. Download
`native-avx512-<attempt>` from the CI run. Check the native CPU flags in
`availability.json` and the four passing `benchmark-evidence.json` files.
Verify Phase 3 and Phase 4, then check all workflows for the same PR head or
push commit.

## Clean up

After the native job and upload finish, delete the VM and its boot disk. If
preparation or CI fails, perform the same cleanup when that attempt is over.
Remove the Actions variable only if it still points to this runner. Check
that GitHub deregistered the runner. If the one-shot runner never accepted
a job, remove that runner registration as part of cleanup.

```bash
current_label=$(gh variable list --repo "$repo" --json name,value --jq \
  '.[]|select(.name=="SFG_AVX512_RUNNER")|.value')
if [ "$current_label" = "$label" ]; then
  gh variable delete SFG_AVX512_RUNNER --repo "$repo"
fi
gcloud compute instances delete "$vm" --project="$project" --zone="$zone" \
  --delete-disks=boot --quiet
gcloud compute instances list --project="$project" --filter="name=$vm"
gcloud compute disks list --project="$project" --filter="name=$vm"
gh api "repos/$repo/actions/runners" --jq \
  ".runners[] | select(.name == \"$vm\") | {id,name,status}"
[ ! -f "$scratch/iap-key" ] || unlink "$scratch/iap-key"
[ ! -f "$scratch/iap-key.pub" ] || unlink "$scratch/iap-key.pub"
```

Retain the CI artifact and the reusable project, network, and budget. Each
subsequent native benchmark needs another runner.
