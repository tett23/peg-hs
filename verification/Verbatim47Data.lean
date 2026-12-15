import VerbatimChunks
namespace PegHs.MetaExecution.Verbatim47Data
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def chunk0 : List Char := "\nimport Data.Char (isSpace)\nimport Data.Text (Text)\nimport quali".toList
def chunk1 : List Char := "fied Data.Text as T\nimport Peg.Grammar\nimport Peg.Grammar.Assemb".toList
def chunk2 : List Char := "le\nimport Peg.Grammar.SelfHostedSupport\n".toList
def suffix3 : List Char := ['}', '%']
theorem rest3 : verbatimRest suffix3 = ['}', '%'] := rfl
def suffix2 : List Char := chunk2 ++ suffix3
theorem safe2 : safeChunk chunk2 = true := by decide +kernel
theorem rest2 : verbatimRest suffix2 = ['}', '%'] := by
  rw [suffix2, invariant1_safe_chunk chunk2 suffix3 safe2]
  exact rest3
def suffix1 : List Char := chunk1 ++ suffix2
theorem safe1 : safeChunk chunk1 = true := by decide +kernel
theorem rest1 : verbatimRest suffix1 = ['}', '%'] := by
  rw [suffix1, invariant1_safe_chunk chunk1 suffix2 safe1]
  exact rest2
def suffix0 : List Char := chunk0 ++ suffix1
theorem safe0 : safeChunk chunk0 = true := by decide +kernel
theorem rest0 : verbatimRest suffix0 = ['}', '%'] := by
  rw [suffix0, invariant1_safe_chunk chunk0 suffix1 safe0]
  exact rest1
#print axioms rest0
end PegHs.MetaExecution.Verbatim47Data
