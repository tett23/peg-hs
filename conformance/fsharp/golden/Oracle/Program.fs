// Parses each input with FSharpChecker.ParseFile and writes one line per input:
//   <path> TAB <accept|reject|crash|timeout> TAB <first error, or ->
// Usage: Oracle ROOT < paths
// The paths on the standard input are relative to ROOT, one per line.
open System
open System.IO
open FSharp.Compiler.CodeAnalysis
open FSharp.Compiler.Diagnostics
open FSharp.Compiler.Text

let checker = FSharpChecker.Create()

let oneLine (s: string) =
    s.Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ')

let parse (root: string) (path: string) =
    let text = File.ReadAllText(Path.Combine(root, path))
    let isScript = path.EndsWith(".fsx", StringComparison.Ordinal)
    // Each input is parsed as the last file of an executable, so that a file
    // without a namespace or module declaration is not an error (FS0222). That
    // error is about the place of the file in a project, not about its syntax.
    let options =
        { FSharpParsingOptions.Default with
            SourceFiles = [| path |]
            IsInteractive = isScript
            IsExe = true }
    let job = checker.ParseFile(path, SourceText.ofString text, options, cache = false)
    let result = Async.RunSynchronously(job, timeout = 60000)
    let firstError =
        result.Diagnostics
        |> Array.tryFind (fun d -> d.Severity = FSharpDiagnosticSeverity.Error)
        |> Option.map (fun d ->
            sprintf "%d:%d FS%04d %s" d.StartLine (d.StartColumn + 1) d.ErrorNumber (oneLine d.Message))
        |> Option.defaultValue "-"
    (if result.ParseHadErrors then "reject" else "accept"), firstError

[<EntryPoint>]
let main argv =
    let root = argv.[0]
    let rec loop () =
        match Console.In.ReadLine() with
        | null -> ()
        | path ->
            let verdict, detail =
                try parse root path with
                | :? TimeoutException -> "timeout", "-"
                | e -> "crash", oneLine e.Message
            Console.Out.WriteLine(sprintf "%s\t%s\t%s" path verdict detail)
            loop ()
    loop ()
    0
