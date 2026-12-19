import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of an isomorphism in an induced category.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedCategoryCarrierMaps/article.tex --lean tests/GapInducedCategoryCarrierMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedCategoryCarrierMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedCategoryCarrierMaps "article.tex" "fnv1a64:14181bd065e47f32" with GapInducedCategoryCarrierMaps.vocabulary
