# BabyBear の性能試験

CI の `babybear-benchmark` ジョブは、証明パイプラインで生成した BabyBear クレートと Plonky3 0.8.0 の BabyBear を同じコンパイラとフラグで比較する。AVX2、NEON、fallback ごとに実際の選択バックエンドとレーン数を検査する。

加算、乗算、平方は1,024体要素、内積と radix-2 NTT は4,096体要素を処理する。単体演算の入出力を合わせた容量は12 KiB以下で、両実装のバッファを64バイト境界にそろえる。NTT は長さ4,096の入力に対する1回の変換とし、入力の複製時間を除く。各項目の Criterion の40サンプルから中央値スループットを算出する。比較対象と同じバックエンドが選ばれるため、SPEC §8 の上流比95%を適用する。

各 CI ジョブの Summary と `babybear-benchmark-<backend>-<attempt>` アーティファクトに測定条件と判定が残る。ローカルで同じ測定を実行する場合は、対応する機能を持つホストと`generate_benches = true` を指定して証明パイプラインから生成したクレートを用意する。

```sh
RUSTFLAGS='-C target-cpu=x86-64-v3' SFG_BENCH_BACKEND=avx2 \
  scripts/bench-babybear.sh target/native-babybear target/babybear-benchmark
```

## v0.2.0 の測定記録

単体算術を1,024要素で計測するコミット `ba5d7e31009ab00e779b5b2da216883935ccd5fa` の3構成の測定条件、中央値、判定と生データをワークフローに記録する。[BabyBear 性能試験 CI](https://github.com/takurot/Stark-Field-Gen/actions/runs/49607390478)

先行の4,096要素の統合測定は fallback の加算93.54%、乗算94.64%で基準未達だった。[先行の統合 CI](https://github.com/takurot/Stark-Field-Gen/actions/runs/49601470675)
