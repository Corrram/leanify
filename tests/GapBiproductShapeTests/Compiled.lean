import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preserving biproducts of a fixed shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductShapeTests/article.tex --lean tests/GapBiproductShapeTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductShapeTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductShapeTests "article.tex" "fnv1a64:497ff7fed47b6e3a" with GapBiproductShapeTests.vocabulary
