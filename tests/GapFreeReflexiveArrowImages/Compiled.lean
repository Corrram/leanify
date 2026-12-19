import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows in the free category of a reflexive quiver.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeReflexiveArrowImages/article.tex --lean tests/GapFreeReflexiveArrowImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeReflexiveArrowImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeReflexiveArrowImages "article.tex" "fnv1a64:8c966bef10e8b90b" with GapFreeReflexiveArrowImages.vocabulary
