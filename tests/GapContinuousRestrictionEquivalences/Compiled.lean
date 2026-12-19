import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a continuous action along an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousRestrictionEquivalences/article.tex --lean tests/GapContinuousRestrictionEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousRestrictionEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousRestrictionEquivalences "article.tex" "fnv1a64:f7aecc7af8b1fd81" with GapContinuousRestrictionEquivalences.vocabulary
