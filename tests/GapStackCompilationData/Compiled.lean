import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compilation of recursive programs.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackCompilationData/article.tex --lean tests/GapStackCompilationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackCompilationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackCompilationData "article.tex" "fnv1a64:c65e970a373e6a13" with GapStackCompilationData.vocabulary
