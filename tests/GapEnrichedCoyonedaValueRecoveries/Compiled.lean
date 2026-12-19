import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the enriched coyoneda section correspondence.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedCoyonedaValueRecoveries/article.tex --lean tests/GapEnrichedCoyonedaValueRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedCoyonedaValueRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedCoyonedaValueRecoveries "article.tex" "fnv1a64:0999b5c4682cccb2" with GapEnrichedCoyonedaValueRecoveries.vocabulary
