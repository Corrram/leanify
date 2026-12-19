import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction by equal continuous homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousRestrictionComparisons/article.tex --lean tests/GapContinuousRestrictionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousRestrictionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousRestrictionComparisons "article.tex" "fnv1a64:beedd3ce417a8a24" with GapContinuousRestrictionComparisons.vocabulary
