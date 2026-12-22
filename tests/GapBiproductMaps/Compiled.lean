import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Split diagrams and biproduct comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductMaps/article.tex --lean tests/GapBiproductMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductMaps "article.tex" "fnv1a64:e3f3161ca1dcb9c4" with GapBiproductMaps.vocabulary
