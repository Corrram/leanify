import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in the free category of a reflexive quiver.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeReflexiveCategories/article.tex --lean tests/GapFreeReflexiveCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeReflexiveCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeReflexiveCategories "article.tex" "fnv1a64:713797566adb32b3" with GapFreeReflexiveCategories.vocabulary
