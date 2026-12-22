import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction along maps of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingRestrictionPseudofunctors/article.tex --lean tests/GapRingRestrictionPseudofunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingRestrictionPseudofunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingRestrictionPseudofunctors "article.tex" "fnv1a64:63b7ca12279f65b8" with GapRingRestrictionPseudofunctors.vocabulary
