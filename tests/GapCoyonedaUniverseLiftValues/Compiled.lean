import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Removing the lift of a Coyoneda value.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaUniverseLiftValues/article.tex --lean tests/GapCoyonedaUniverseLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaUniverseLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaUniverseLiftValues "article.tex" "fnv1a64:478c7fb6248fd081" with GapCoyonedaUniverseLiftValues.vocabulary
