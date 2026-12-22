import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pell solutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPellSolutionData/article.tex --lean tests/GapPellSolutionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPellSolutionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPellSolutionData "article.tex" "fnv1a64:08cbe634fd0fd3dc" with GapPellSolutionData.vocabulary
