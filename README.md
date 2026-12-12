# Stark-Field-Gen

> Formally verified (Lean 4) SIMD finite-field crate generator for STARK prime fields.

STARK向けの31-bit / 64-bit素体（BabyBear, KoalaBear, Mersenne31, Goldilocks）について、Lean 4で算術の正しさとオーバーフローが起きないことを証明し、AVX2 / AVX-512 / NEON対応のRustクレートを自動生成するツール（仮称：`stark-field-gen`）です。生成するクレートは [Plonky3](https://github.com/Plonky3/Plonky3) の `p3-field` と互換にすることを目指します。

## ステータス

**仕様策定段階です。** まだ実装はありません。機能仕様は [docs/SPEC.md](docs/SPEC.md) にあります。

## 目指すもの

- **検証済みの算術:** Montgomery乗算や特殊簡約などの各演算を、Lean 4で `ZMod p` 上の体演算と一致すると証明する。SIMDの各レーンがスカラー演算と一致することも証明する
- **証明したものをそのまま出力:** Lean内で定義した低レベルIR（`SimdIR`）に対して証明し、同じIRを機械的にRustへ書き出す。証明とIRの対応はマニフェストで照合する
- **小さく、列挙できるTCB:** 標準の3公理（`propext`, `Classical.choice`, `Quot.sound`）のみを許可する。信頼する要素はすべて `PROVENANCE.json` に記録する
- **ドロップイン互換:** 固定したバージョンの `p3-field` のトレイトを実装し、上流の型と同じ値の範囲・同じ直列化形式を持たせる
- **再現性と監査:** 同じ入力からはバイト単位で同一のクレートを生成する。`audit` は信頼する設定からクレートを作り直して比較する

## 対象

| 素体 | 素数 $p$ | 表現 |
| --- | --- | --- |
| BabyBear | $2^{31} - 2^{27} + 1$ | Montgomery |
| KoalaBear | $2^{31} - 2^{24} + 1$ | Montgomery |
| Mersenne31 | $2^{31} - 1$ | Non-canonical |
| Goldilocks | $2^{64} - 2^{32} + 1$ | Non-canonical |

対象バックエンドは `x86_64`（AVX2, AVX-512）、`aarch64`（NEON）、およびポータブルなスカラー実装です。

## 想定しているCLI

```sh
stark-field-gen verify   --config field_spec.toml
stark-field-gen generate --config field_spec.toml --out ./verified-babybear
stark-field-gen audit    --crate ./verified-babybear --config <trusted.toml> --generator-rev <rev>
```

## ロードマップ

| フェーズ | 内容 |
| --- | --- |
| Phase 0 | 技術検証：BabyBearのスカラーMontgomery乗算の証明からRust生成まで |
| Phase 1 | BabyBear + AVX2 / NEON、Plonky3アダプター |
| Phase 2 | KoalaBear, Mersenne31 |
| Phase 3 | Goldilocks, AVX-512 |
| Phase 4 (v1.0) | 31-bitカスタム素数、GitHub Actions向け監査アクション |

詳細は [docs/SPEC.md](docs/SPEC.md) の §9 を参照してください。
