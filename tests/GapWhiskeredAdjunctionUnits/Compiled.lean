import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of postcomposition adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredAdjunctionUnits/article.tex --lean tests/GapWhiskeredAdjunctionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredAdjunctionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredAdjunctionUnits "article.tex" "fnv1a64:2456edcb549f0639" with GapWhiskeredAdjunctionUnits.vocabulary
