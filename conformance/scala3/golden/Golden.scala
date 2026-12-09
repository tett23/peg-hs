//> using scala 3.10.1
//> using dep org.scala-lang::scala3-compiler:3.10.1

// Decides the expectation of each candidate with the Scala 3.10.1 compiler (ADR 0116).
// It reads one repo-relative path per line from the standard input, parses each file with
// -Ystop-after:parser and the options of its `//> using options` lines, and writes one line
// per file: `<path>\taccept`, `<path>\treject`, or `<path>\texclude\t<reason>`.
// The first argument is the root of the extracted archive.

import dotty.tools.dotc.{CompilationUnit, Compiler, Driver}
import dotty.tools.dotc.core.Contexts.{Context, ctx}
import dotty.tools.dotc.reporting.{Reporter, StoreReporter}
import dotty.tools.io.AbstractFile

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import java.util.concurrent.{Callable, Executors, TimeUnit, TimeoutException}
import scala.io.StdIn
import scala.jdk.CollectionConverters.*

final class ParseDriver extends Driver:
  var units: List[CompilationUnit] = Nil
  var optionErrors: Boolean = false

  override protected def doCompile(compiler: Compiler, files: List[AbstractFile])(using Context): Reporter =
    // Errors before the run come from the options, not from the parser.
    if ctx.reporter.hasErrors then
      optionErrors = true
      ctx.reporter
    else
      val run = compiler.newRun
      run.compile(files)
      units = run.units
      ctx.reporter

/** The options of the `//> using options` (and `option`) lines, split as scala-cli splits them. */
def usingOptions(text: String): List[String] =
  val Directive = """^//>\s*using\s+options?\s+(.*)$""".r
  text.linesIterator.toList.flatMap {
    case Directive(rest) =>
      """"([^"]*)"|(\S+)""".r.findAllMatchIn(rest)
        .map(m => Option(m.group(1)).getOrElse(m.group(2)).stripSuffix(","))
        .filter(_.nonEmpty).toList
    case _ => Nil
  }

/** Older or migration source versions, which ADR 0116 excludes. */
def migrationSource(opts: List[String]): Boolean =
  val values = opts.zipWithIndex.flatMap {
    case (o, _) if o.startsWith("-source:") => List(o.stripPrefix("-source:"))
    case ("-source", i) if i + 1 < opts.length => List(opts(i + 1))
    case _ => Nil
  }
  values.exists(v => v.contains("migration") || v.startsWith("2."))

/** Options that write files or stop at another phase are dropped. */
def keptOptions(opts: List[String]): List[String] =
  opts.filterNot(o => o == "-rewrite" || o.startsWith("-Ystop-after") || o.startsWith("-Ystop-before"))

def judge(root: Path, rel: String): String =
  val file = root.resolve(rel)
  val bytes = Files.readAllBytes(file)
  val text = new String(bytes, StandardCharsets.UTF_8)
  val opts = usingOptions(text)
  if migrationSource(opts) then "exclude\tsource-migration"
  else
    val reporter = new StoreReporter(null)
    val driver = new ParseDriver
    val args = (List("-usejavacp", "-color:never") ++ keptOptions(opts) ++ List("-Ystop-after:parser", file.toString)).toArray
    driver.process(args, reporter)
    if driver.optionErrors then "exclude\toptions"
    else
      // The parser turns an XML literal into trees under _root_.scala.xml.
      val xml = driver.units.exists(_.untpdTree.toString.contains("Select(Select(Ident(_root_),scala),xml)"))
      if xml then "exclude\txml"
      else if reporter.hasErrors then "reject"
      else "accept"

@main def golden(root: String, timeoutSeconds: Int): Unit =
  val rootPath = Paths.get(root)
  val pool = Executors.newCachedThreadPool(r =>
    val t = new Thread(null, r, "parse", 512L * 1024 * 1024)
    t.setDaemon(true)
    t)
  Iterator.continually(StdIn.readLine()).takeWhile(_ != null).filter(_.nonEmpty).foreach { rel =>
    val fut = pool.submit(new Callable[String] { def call(): String = judge(rootPath, rel) })
    val result =
      try fut.get(timeoutSeconds.toLong, TimeUnit.SECONDS)
      catch
        case _: TimeoutException => fut.cancel(true); "exclude\ttimeout"
        case e: Throwable => "exclude\tcrash"
    println(s"$rel\t$result")
    Console.out.flush()
  }
