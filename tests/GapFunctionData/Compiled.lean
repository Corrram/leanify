import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibers and finitary operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctionData/article.tex --lean tests/GapFunctionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctionData "article.tex" "fnv1a64:2abd1f3d37a4173e" with GapFunctionData.vocabulary
