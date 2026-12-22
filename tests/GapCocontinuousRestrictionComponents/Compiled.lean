import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocontinuous pushforward on underlying presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapCocontinuousRestrictionComponents/article.tex --lean tests/GapCocontinuousRestrictionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCocontinuousRestrictionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCocontinuousRestrictionComponents "article.tex" "fnv1a64:1d3f7475d8f2e154" with GapCocontinuousRestrictionComponents.vocabulary
