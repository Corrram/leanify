import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the universe lifted coyoneda component.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedCoyonedaComponentRecoveries/article.tex --lean tests/GapLiftedCoyonedaComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedCoyonedaComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedCoyonedaComponentRecoveries "article.tex" "fnv1a64:df54680899050137" with GapLiftedCoyonedaComponentRecoveries.vocabulary
