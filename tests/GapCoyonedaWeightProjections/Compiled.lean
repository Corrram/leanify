import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection from a cone weighted by a representable.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaWeightProjections/article.tex --lean tests/GapCoyonedaWeightProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaWeightProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaWeightProjections "article.tex" "fnv1a64:34160b5c1ac103f5" with GapCoyonedaWeightProjections.vocabulary
