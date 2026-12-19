import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit for pushout products.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutProductUnitMaps/article.tex --lean tests/GapPushoutProductUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutProductUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutProductUnitMaps "article.tex" "fnv1a64:330284731c5852c1" with GapPushoutProductUnitMaps.vocabulary
