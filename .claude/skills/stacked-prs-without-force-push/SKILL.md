---
name: stacked-prs-without-force-push
description: Use when working on stacked PRs in this repo (force-push is forbidden) — updating an upper branch after a lower PR changes, landing a stack, or cleaning up worktrees and merged branches.
---

# Stacked PRs without force-push

**Context:** Phase work here ships as stacked PRs, one per issue group, each based on the previous branch. Force-push and direct pushes to main are forbidden.

## Updating an upper branch
- When a lower PR gets new commits, merge the lower branch into the upper one (`git merge origin/<lower>`) instead of rebasing. A pushed rebase needs a force-push.
- If you already rebased locally to test, reset to the remote head, merge, and cherry-pick your new commits. Check `git diff --quiet <tested> HEAD` so the pushed tree equals the tested one.

## Landing a stack
- Merge bottom-up with merge commits (`gh pr merge N --merge`), never squash. A squash rewrites the base that the upper branches are built on.
- After each merge, retarget the next PR before merging it: `gh pr edit N --base main`, then check `mergeable`.
- Afterwards, confirm CI on main for each merge commit, and that the milestone's issues closed.

## Cleanup
- Remove worktrees with `git worktree remove <path>`, never `rm -rf`. A worktree whose `.lake/packages` is a symlink to the main checkout's copy is safe: the shared Mathlib packages stay intact. Check with `du -sh .lake/packages`.
- Delete merged branches with `git branch -d` and `git push origin --delete`. GitHub may already have deleted the head branch, in which case the push error is harmless. Confirm with `git ls-remote --heads origin`.
- In zsh, a string variable holding several branch names is not word-split. List the names literally in a `for` loop.
