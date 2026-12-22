import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components and universal comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologicalSquares/article.tex --lean tests/GapHomologicalSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologicalSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologicalSquares "article.tex" "fnv1a64:791097fdaff44f11" with GapHomologicalSquares.vocabulary
