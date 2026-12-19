import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations over an intermediate algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftingPresentationRelations/article.tex --lean tests/GapLiftingPresentationRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftingPresentationRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftingPresentationRelations "article.tex" "fnv1a64:8dcb8f33ee79237a" with GapLiftingPresentationRelations.vocabulary
