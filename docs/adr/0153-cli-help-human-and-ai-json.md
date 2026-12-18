# ADR 0153: `peg-hs help` コマンドと引数なし起動時の人間向けおよび AI 向け構造化 JSON ヘルプ出力

Status: accepted-pending

## 文脈

現状、`peg-hs` CLI（[packages/peg-cli/app/Main.hs](../../packages/peg-cli/app/Main.hs)）は `help` サブコマンドを備えているものの、出力は人間向けのプレーンテキスト（`overview` および `commandHelp`）に限られる。
そのため、AI エージェントや自動化スクリプトが各コマンドの引数、オプション、および使用例を取得するには非構造化テキストを解析する必要がある。

また、引数なしで `peg-hs` を起動すると `overview` を標準エラー出力へ出して終了コード `2` で終了するため、初めて実行した利用者がヘルプを確認するだけでもエラー扱いとなる。
そこで本 ADR では、`peg-hs help [<SUBCOMMAND>...] [--human | --ai]` による構造化 JSON 出力と、引数なし起動時に標準出力へ人間向けヘルプおよび `--ai` 案内を返す仕様を定める。

## 調査した事項

`.worktrees/proposal-adrs` のコードベースを調査し、以下の事実を確認した。

- [packages/peg-cli/app/Main.hs](../../packages/peg-cli/app/Main.hs#L23-L40) では `commands` リストに `gen`、`fmt`、`lint`、`label`、`lsp`、`parse`、`test`、`ffi`、`highlight` の 9 個の `Command` が登録されており、`overview` がルートヘルプ文字列を生成する。
- [packages/peg-cli/app/Main.hs](../../packages/peg-cli/app/Main.hs#L47-L55) の `dispatch` は、`[]`（引数なし）のとき `hPutStr stderr overview >> pure (ExitFailure 2)` を返し、`["-h"]`、`["--help"]`、`["help"]` のとき `putStr overview >> pure ExitSuccess` を返す。`["help", name]` は `lookupCommand name` で見つければ `commandHelp c` を標準出力へ出し、見つからなければ `unknown name` で標準エラー出力へ出して `ExitFailure 2` を返す。`"help" : _` で 2 個以上の引数が続く場合は `usageError "help takes at most one command"` となる。
- [packages/peg-cli/app/Options.hs](../../packages/peg-cli/app/Options.hs#L20-L40) では `Command` レコードが `cmdName`、`cmdSummary`、`cmdArguments`、`cmdDescription`、`cmdOptions`（`[Opt]`）、`cmdExamples`（`[(String, String)]`）の構造化データとして定義されており、`Opt` も `optLong`、`optShort`、`optValue`、`optHelp` を保持している。
- [packages/peg-cli/test/Main.hs](../../packages/peg-cli/test/Main.hs#L428-L439) には `goldenVsString "peg-hs help" "test/golden/help.txt"`、`goldenVsString "peg-hs, on stderr" "test/golden/no-command.txt"`、および `testCase "no command is a usage error"`（`pegHs []` が `ExitFailure 2`、`stdout == ""`、`stderr` に `"commands:"` を含む）が存在する。同ファイル 455〜458 行目には `testCase "help with two commands is a usage error (ADR 0081)"`（`pegHs ["help", "gen", "fmt"]` が `ExitFailure 2` かつ `stdout == ""`）がある。
- [packages/peg-cli/peg-cli.cabal](../../packages/peg-cli/peg-cli.cabal#L64-L75) の `build-depends` には `aeson` が含まれておらず、`text` と `bytestring` のみに依存している。

## 実装すること

### 1. `help` サブコマンドの `--human` / `--ai` 対応

[packages/peg-cli/app/Main.hs](../../packages/peg-cli/app/Main.hs#L47-L56) の `help` 分岐を拡張し、`peg-hs help [<SUBCOMMAND>...] [--human | --ai]` を解釈する。
`--human` と `--ai` は排他オプションとし、同時指定された場合は標準出力を空のまま標準エラー出力へ排他エラーを出して終了コード `2` で終了する。

`--human` と `--ai` のどちらも指定しない場合は、`--human` が指定されたものとして扱う。
また、`--human` / `--ai` の外に 2 個以上の不明な位置引数や存在しないサブコマンド名が指定された場合（既存の `peg-hs help gen fmt` を含む）は、標準出力を空のまま標準エラー出力へエラーを出して終了コード `2` で終了する。

### 2. 引数なし起動時の振る舞い変更と `AI Help:` 案内

[packages/peg-cli/app/Main.hs](../../packages/peg-cli/app/Main.hs#L49) の `[]` 分岐を変更し、引数なし起動時は `overview` を標準出力へ出力して終了コード `0`（`ExitSuccess`）で終了する。
この変更に伴い、[packages/peg-cli/test/Main.hs](../../packages/peg-cli/test/Main.hs#L429) および 435〜439 行目の引数なし時エラーテストを更新する。

`overview`（`peg-hs` 引数なし、`peg-hs help`、`peg-hs help --human`、`peg-hs --help`、`peg-hs -h` で共通）には、`help` 自身を含む全サブコマンド名と概要を並べたサブコマンド一覧を含め、その末尾に `AI Help:` 節として `peg-hs help [<SUBCOMMAND>...] --ai` の案内文を追加する（将来サブコマンドを持つ親コマンドを追加する場合も同様にサブコマンド一覧を含める）。
既存の `peg-hs --help` / `-h` および `peg-hs <command> --help` / `-h` は後方互換のため人間向けテキスト出力のまま維持する。

### 3. `--ai` 構造化 JSON 出力

`--ai` 指定時は、ルート `peg-hs`（`<SUBCOMMAND>...` が空）または `lookupCommand` で解決した対象 `Command` のメタデータから `HelpAiDocument` を構築し、[voxid ADR 0055](https://github.com/tett23/voxid/blob/main/docs/adr/0055-cli-help-human-and-ai-json.md) に準拠した単一の JSON オブジェクト（`schema_version: "1"`、`command`、`path`、`about`、`usage`、`args`、`options`、`subcommands`、`examples`）を標準出力へ出力して終了コード `0` で終了する。
ルート `peg-hs help --ai` の `subcommands` 配列には、`commands` リストの 9 コマンドに加えて `help` 自身も含む全 10 コマンドの名前と概要を含める。

JSON の直列化は [packages/peg-cli/peg-cli.cabal](../../packages/peg-cli/peg-cli.cabal) に新規パッケージを追加せず、`Data.Text` / `Data.ByteString.Builder` による軽量な JSON エスケープおよび出力関数で実装する。
`Command` には既に `cmdArguments`、`cmdOptions`、`cmdExamples` が揃っているため、各コマンドの仕様をそのまま JSON フィールドへ写像できる。

## 実装しないこと

- `help` 以外の通常コマンド（`gen`、`fmt`、`parse` 等）へ `--ai` 出力オプションを一括導入すること。
- `peg-hs --help` や `peg-hs <command> --help` の出力形式を JSON へ置き換えること。
- `peg-cli` に `aeson` 依存を追加すること、および外部配布用の独立した JSON Schema ファイルの自動生成。

## 型とデータ構造

[packages/peg-cli/app/Options.hs](../../packages/peg-cli/app/Options.hs)（または新設する `HelpJson` モジュール）に定義する型を以下に示す。

```haskell
data HelpMode
  = HelpHuman
  | HelpAi
  deriving (Eq, Show)

data HelpAiDocument = HelpAiDocument
  { haSchemaVersion :: String -- "1"
  , haCommand :: String
  , haPath :: [String]
  , haAbout :: Maybe String
  , haUsage :: String
  , haArgs :: [HelpAiArg]
  , haOptions :: [HelpAiOption]
  , haSubcommands :: [HelpAiSubcommand]
  , haExamples :: [String]
  }
  deriving (Eq, Show)

data HelpAiArg = HelpAiArg
  { haaName :: String
  , haaValueName :: Maybe String
  , haaRequired :: Bool
  , haaMultiple :: Bool
  , haaHelp :: Maybe String
  , haaPossibleValues :: [String]
  }
  deriving (Eq, Show)

data HelpAiOption = HelpAiOption
  { haoLong :: Maybe String
  , haoShort :: Maybe Char
  , haoValueName :: Maybe String
  , haoRequired :: Bool
  , haoTakesValue :: Bool
  , haoHelp :: Maybe String
  , haoPossibleValues :: [String]
  , haoEnv :: Maybe String
  }
  deriving (Eq, Show)

data HelpAiSubcommand = HelpAiSubcommand
  { hasName :: String
  , hasAbout :: Maybe String
  }
  deriving (Eq, Show)
```

## CLI の呼び出しとヘルプ

呼び出し構文は `peg-hs help [<SUBCOMMAND>...] [--human | --ai]` とする。
主な実行例は以下のとおりである。

- `peg-hs`（引数なし起動: ルートの人間向けヘルプと `AI Help:` 案内を標準出力へ出力、終了コード `0`）
- `peg-hs help`（同上）
- `peg-hs help --human`（同上）
- `peg-hs help --ai`（ルートの構造化 JSON ヘルプを標準出力へ出力、終了コード `0`）
- `peg-hs help gen --ai`（`gen` コマンドの構造化 JSON ヘルプ）
- `peg-hs gen --help`（後方互換の人間向けヘルプ、終了コード `0`）

`peg-hs` 引数なし、`peg-hs help`、および `peg-hs help --human` の標準出力イメージを以下に示す。

```text
usage: peg-hs <command> [options] [arguments]

commands:
  gen        generate a Haskell module from a grammar
  fmt        format grammars
  lint       lint grammars
  label      insert the labels that are shown to be safe
  lsp        run the language server on standard input and output
  parse      parse an input with a grammar and show its AST and CST
  test       parse the examples of grammars and compare the results
  ffi        write the sources of a C library that parses with a grammar
  highlight  generate lexical highlighting
  help       show the commands, or the help of a command

options:
  -h, --help    show this help
  --version     show the version of peg-hs

Run peg-hs help <command> for the options and examples of a command. An option that
takes a value takes it as --name VALUE or as --name=VALUE.

AI Help:
  Run `peg-hs help [<SUBCOMMAND>...] --ai` for machine-readable JSON help.
```

`peg-hs help gen --ai` の標準出力 JSON イメージを以下に示す。

```json
{
  "schema_version": "1",
  "command": "gen",
  "path": ["peg-hs", "gen"],
  "about": "generate a Haskell module from a grammar",
  "usage": "peg-hs gen [options] GRAMMAR.hpeg",
  "args": [
    {
      "name": "GRAMMAR.hpeg",
      "value_name": "GRAMMAR.hpeg",
      "required": true,
      "multiple": false,
      "help": null,
      "possible_values": []
    }
  ],
  "options": [
    {
      "long": "output",
      "short": "o",
      "value_name": "FILE",
      "required": false,
      "takes_value": true,
      "help": "write the module to FILE",
      "possible_values": [],
      "env": null
    }
  ],
  "subcommands": [],
  "examples": [
    "peg-hs gen grammar/Expr.hpeg -o src/Expr/Parser.hs"
  ]
}
```

## 不変条件

- `I1`: `peg-hs help` は `--human` と `--ai` の同時指定を排他エラーとして標準エラー出力で拒否し（終了コード `2`）、どちらも指定しない場合は `--human` 指定時と同一の人間向けヘルプ（ルートでは `help` 自身を含む全サブコマンド名と概要の一覧を含む）を標準出力へ出力して終了コード `0` で終了する。
- `I2`: `peg-hs`（引数なし）は、終了コード `0` でサブコマンド一覧（`help` 自身を含む各サブコマンド名と概要）を含む人間向けルートヘルプを標準出力へ出力し（標準エラー出力は空）、その末尾に `AI Help:` 節と `--ai` の案内（`peg-hs help [<SUBCOMMAND>...] --ai`）を含む。
- `I3`: `peg-hs help [<SUBCOMMAND>...] --ai` は、存在するコマンドパスに対して `schema_version`（`"1"`）、`command`、`path`、`about`、`usage`、`args`、`options`、`subcommands`（ルートでは `help` 自身を含む全サブコマンド）、`examples` を含む単一の有効な JSON オブジェクトのみを標準出力へ出力して終了コード `0` で終了する。
- `I4`: `peg-hs help <SUBCOMMAND>...` に存在しないサブコマンド名または余分な 2 個目以降のサブコマンド名が含まれる場合、`--human` と `--ai` のいずれを指定しても標準出力へ何も出力せず、標準エラー出力へエラーを出力して終了コード `2` で終了する。
- `I5`: `peg-hs --help`、`peg-hs -h`、および各コマンドの `--help` / `-h` は、後方互換として人間向けヘルプを標準出力へ出して終了コード `0` で終了する。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `peg-hs`（引数なし） | サブコマンド一覧を含むルートの人間向けヘルプと `AI Help:` 案内を標準出力へ出し、終了コード `0` | `I2` |
| `peg-hs help` | `--human` と同一のルート人間向けヘルプを標準出力へ出し、終了コード `0` | `I1` |
| `peg-hs help --human --ai` | 排他エラーを標準エラーへ出し、終了コード `2` | `I1` |
| `peg-hs help --ai` | `path: ["peg-hs"]` かつ `subcommands` に `help` 自身を含む全 10 コマンドを含む有効な JSON を出力し、終了コード `0` | `I3` |
| `peg-hs help gen --ai` | `path: ["peg-hs", "gen"]` の有効な JSON を出力し、終了コード `0` | `I3` |
| `peg-hs help unknown-cmd --ai` | 標準出力は空、標準エラーへエラーを出力し、終了コード `2` | `I4` |
| `peg-hs help gen fmt --ai` | 2 個目の位置引数が不正なため標準出力は空、標準エラーへエラーを出力し、終了コード `2` | `I4` |
| `peg-hs gen --help` | `gen` の人間向けヘルプを標準出力へ出し、終了コード `0` | `I5` |

## 受けいれ条件

- `A1`: `cabal test peg-cli-test` で、`peg-hs` 引数なし起動、`peg-hs help` の `--human` 既定動作、`--human --ai` 排他、`--ai` 構造化 JSON 出力、不明コマンド時の終了コード `2`、および既存 `--help` 互換を検証するテストがすべてパスする。

## テスト設計

[packages/peg-cli/test/Main.hs](../../packages/peg-cli/test/Main.hs) に以下のテストを追加し、あわせて `test/golden/help.txt` を更新し、引数なし起動時のエラーテストを終了コード `0` の成功テストへ置き換える。

- `ADR 0153 I1: help defaults to human and rejects conflicting flags`: `peg-hs help` と `peg-hs help --human` の標準出力一致、および `peg-hs help --human --ai` の終了コード `2` かつ標準出力空を検証する。
- `ADR 0153 I2: no args outputs human help with AI Help guidance`: `peg-hs`（引数なし）が終了コード `0`、標準エラー空で標準出力へ人間向けヘルプと `AI Help:` 案内を出力することを検証する。
- `ADR 0153 I3: help --ai outputs valid JSON for root and commands`: `peg-hs help --ai` および全登録コマンドに対する `peg-hs help <cmd> --ai` の標準出力を JSON パースし、`schema_version == "1"` と全必須フィールドの存在を検証する。
- `ADR 0153 I4: help unknown subcommand fails with exit 2`: `peg-hs help unknown-cmd`、`peg-hs help unknown-cmd --ai`、`peg-hs help gen fmt --ai` が終了コード `2`、標準出力空、標準エラー非空になることを検証する。
- `ADR 0153 I5, A1: legacy --help flags remain human readable`: `peg-hs --help`、`peg-hs -h`、`peg-hs gen --help` が終了コード `0` で人間向けヘルプを標準出力へ返すことを検証する。

## トレードオフ

引数なし起動を終了コード `2` の標準エラー出力から終了コード `0` の標準出力へ変更すると、引数なしで失敗することを期待していた既存テスト（[packages/peg-cli/test/Main.hs](../../packages/peg-cli/test/Main.hs#L429) および 435〜439 行目）の更新が必要になる。
しかし、利用者と AI エージェントの双方が初回実行でコマンド一覧と `--ai` 導線を正常に受け取れる利点が上回る。

また、`aeson` を追加せず自前で JSON を直列化する方式はビルド依存を増やさない利点がある一方、文字列エスケープのバグを防ぐ注意が要る。
制御文字、`"`、および `\` のエスケープをテストで検証することで安全性を確保する。

## 参考文献

- [voxid ADR 0055: `voxid help` コマンドによる人間向け・AI 向け構造化 JSON ヘルプ出力](https://github.com/tett23/voxid/blob/main/docs/adr/0055-cli-help-human-and-ai-json.md)
