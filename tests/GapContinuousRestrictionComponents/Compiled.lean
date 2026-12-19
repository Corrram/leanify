import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction on underlying presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousRestrictionComponents/article.tex --lean tests/GapContinuousRestrictionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousRestrictionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousRestrictionComponents "article.tex" "fnv1a64:f768798b390f410c" with GapContinuousRestrictionComponents.vocabulary
