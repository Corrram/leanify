import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication in the center of a category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCenterMultiplicationComponentValues/article.tex --lean tests/GapCenterMultiplicationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCenterMultiplicationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCenterMultiplicationComponentValues "article.tex" "fnv1a64:ab0a952b50437af8" with GapCenterMultiplicationComponentValues.vocabulary
