import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products from infinite places.
Regenerate the pin with

    lake exe leanify prepare tests/GapInfinitePlaceProducts/article.tex --lean tests/GapInfinitePlaceProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInfinitePlaceProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInfinitePlaceProducts "article.tex" "fnv1a64:16b4abeddbdde429" with GapInfinitePlaceProducts.vocabulary
