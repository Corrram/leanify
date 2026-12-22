import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar multiplication after sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafifiedProducts/article.tex --lean tests/GapSheafifiedProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafifiedProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafifiedProducts "article.tex" "fnv1a64:22fc97a82e79a28d" with GapSheafifiedProducts.vocabulary
