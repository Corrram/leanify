import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparisons for biproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductPresentations/article.tex --lean tests/GapBiproductPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductPresentations "article.tex" "fnv1a64:5db90dd85e72b386" with GapBiproductPresentations.vocabulary
