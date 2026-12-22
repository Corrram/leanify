import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successive restrictions of a continuous action.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousRestrictionCompositions/article.tex --lean tests/GapContinuousRestrictionCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousRestrictionCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousRestrictionCompositions "article.tex" "fnv1a64:415cef2e980f0a97" with GapContinuousRestrictionCompositions.vocabulary
