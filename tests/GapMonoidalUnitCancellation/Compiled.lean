import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit comparison and its inverse cancel.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalUnitCancellation/article.tex --lean tests/GapMonoidalUnitCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalUnitCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalUnitCancellation "article.tex" "fnv1a64:a45886ffb31692b7" with GapMonoidalUnitCancellation.vocabulary
