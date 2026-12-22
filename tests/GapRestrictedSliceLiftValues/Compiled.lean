import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting a triangle to a restricted slice category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSliceLiftValues/article.tex --lean tests/GapRestrictedSliceLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSliceLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSliceLiftValues "article.tex" "fnv1a64:c706b1a0e1862ab1" with GapRestrictedSliceLiftValues.vocabulary
