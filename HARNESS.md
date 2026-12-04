# 静的ハーネス

このクレートの腐敗と Rust 固有の落とし穴を、機械で捕まえるための仕組み。
入口は `scripts/check.sh` の1つだけ。CI（`.github/workflows/ci.yml`）も同じスクリプトを回す。

```sh
scripts/check.sh          # 全段実行。最初の失敗段で止まらず、失敗段数を数えて終了する
OFFLINE=1 scripts/check.sh  # 依存がローカルキャッシュにある環境向け
```

## 何をどの段で捕まえるか

| 落とし穴・腐敗 | 段 | 仕組み |
|---|---|---|
| 到達可能な panic（`unwrap`、添字アクセス、算術の副作用） | clippy | `unwrap_used` / `indexing_slicing` / `arithmetic_side_effects` を warn にし、`-D warnings` で落とす。正当な箇所は直すか、理由付き `#[expect(..., reason = "...")]` で明示する |
| 暗黙の数値変換（切り捨て・符号反転・ラップ） | clippy | `as_conversions`、`cast_possible_truncation`、`cast_sign_loss`、`cast_possible_wrap` |
| `unsafe` の混入 | rustc | `unsafe_code = "forbid"`。このクレートに unsafe が要る日は来ない前提 |
| ドキュメントの腐敗（公開項目の無文書化、doc リンク切れ） | rustc / rustdoc | `missing_docs`、`missing_debug_implementations`、および `RUSTDOCFLAGS="-D warnings"` での `cargo doc` |
| エラー・panic の契約の無文書化 | clippy (pedantic) | `missing_errors_doc`、`missing_panics_doc`。`# Errors` / `# Panics` 節を強制する |
| 抑制の腐敗（理由のない `#[allow]`、効いていない抑制） | clippy | `allow_attributes_without_reason`。抑制は理由を書き、`#[expect]` なら不要になった時点で警告に戻る |
| 残骸（`todo!`、`dbg!`） | clippy | `todo`、`dbg_macro` |
| 依存の脆弱性・保守終了・yank | cargo-audit / cargo-deny | RustSec advisory DB と照合。脆弱性は deny、保守終了などは warn |
| 依存のライセンス逸脱・出所不明・wildcard 指定 | cargo-deny | `deny.toml` の許可リストと sources 制限 |
| 未使用依存（依存の肥大化） | cargo-machete | 使っていない依存を検出する |
| 整形のドリフト | rustfmt | `cargo fmt --check` |
| ツールチェーンのドリフト | rust-toolchain.toml + `rust-version` | stable 固定＋コンポーネント明示。MSRV は edition 2024 の下限 1.85 を `Cargo.toml` に宣言 |
| テストの腐敗 | cargo test | 全テストを毎回回す（静的ではないが、ハーネスの段として含める） |
| 性能の退行（バージョンを切るたびに遅くなる） | ベンチゲート | `benches/perf.rs` の4シナリオの最速値を `benches/baseline.json` と比較し、+30%＋1ms を超えたら落とす。タイミングはマシン依存なので、ローカル段は CI ではスキップし、代わりに CI の bench ジョブが同一ランナー上で base コミットと当該コミットを続けて測って同じ規則で比較する。意図的な改善のあとは `FUTOMANI_BENCH_UPDATE=1 cargo bench` でベースラインを更新する |
| 公開 API の意図せぬ破壊的変更 | cargo-semver-checks | git ベースライン（既定 HEAD）と比較。202 チェックを実行 |
| 出力バイト列のドリフト（文言・JSON キーと順序・代表式・訪問カウンタ） | cargo test（スナップショット） | `tests/snapshots.rs` が18シナリオ（基本形・矛盾・重複・実現不可能・不足・打ち切り・本体のみ Unsupported・全体 Unsupported・空テスト・Option 2件・enum 2件・範囲つき整数 2件・推定ドメイン・値戻り値 2件）について `--color never` のテキストと JSON を `tests/golden/` とバイト比較する。意図した変更は `UPDATE_GOLDEN=1` で再生成し、diff をレビューして取り込む |
| 候補探索の既定完走と規模のドリフト | cargo test | `tests/candidate_space.rs` が既定（k=7、cap=100,000）での arity 1〜4 の訪問数・相異なる真理値表の数・`truncated = false` を固定する。文法・葉集合・列挙順を変えたら、ここが落ちるのが正しい。型つき生成器についても `Option<bool>` 1引数と3バリアント enum 1引数の訪問数 2,839・候補8件（全振る舞い）、範囲つき整数（0..=3）1引数の訪問数 3,034・候補16件（全振る舞い）を固定している |

lint の採用セットは `Cargo.toml` の `[lints]` にある。土台は clippy の `all` + `pedantic` で、
個別に restriction 系から「panic と暗黙変換」に関わるものだけを追加採用した形。
`clippy.toml` はテスト内での panic 系操作（unwrap / 添字など）だけを許可する。
テストでの panic はアサーションそのものだからである。

## あえて採用しなかったもの（と理由）

- **`#[non_exhaustive]` の強制**（`exhaustive_enums` / `exhaustive_structs`）:
  `DiagnosticStatus` と `Expr` は固定されたオントロジーで、網羅的 match がこのツールの
  正しさの要。Google Rust Style のスキル自身も固定オントロジーには例外を認めている。
- **`missing_docs` 以外の「全部入り」restriction グループ**: restriction には互いに矛盾する
  lint が含まれるため、グループでは有効化しない。個別に意味のあるものだけ採る。
- （解消済み）**cargo-semver-checks**: 初回コミット（fbee895）でベースラインが出来たため
  採用に移した。`check.sh` の最終段で `--baseline-rev`（既定は HEAD＝作業ツリー対
  直近コミット、CI では PR の base）と比較し、公開 API の破壊的変更を検出する。
- **Miri**: unsafe が無いので対象なし。`unsafe_code = "forbid"` を外す日が来たら再検討する。
- **時間ベースの腐敗検知**（依存の鮮度 `cargo outdated` 等）: 鮮度は「古い＝悪い」ではないので
  ゲートにはしない。気になったら手で見る。

## ハーネスでも捕まらない穴（既知）

- 解決済み（RESOLVED）: 深くネストした入力式によるスタック溢れへの対策として、
  フロントエンドは深さの上限を 256 とし、超過時は syn が再帰する前に `Unsupported` を返す。
  元のソース上で区切り記号を数える保守的な検査であり、すべての再帰の安全性を保証するものではない。
- 解決済み（RESOLVED）: レポートのバイト列（文言・JSON・代表式・訪問数）は従来どのテストも
  固定しておらず、互換性の主張が目視頼みだった。2026-11-29 にゴールデンスナップショット
  （`tests/snapshots.rs`）と候補空間の回帰ピン（`tests/candidate_space.rs`）を追加して解消。
  型拡張の設計メモ v2 の不変条件3は、この段を前提に書かれている。
- ロジックの誤り一般。テストと、このツール自身の診断（候補列挙）が担う範囲のみ。
