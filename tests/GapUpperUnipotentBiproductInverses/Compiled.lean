import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse upper triangular shear of a biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapUpperUnipotentBiproductInverses/article.tex --lean tests/GapUpperUnipotentBiproductInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUpperUnipotentBiproductInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUpperUnipotentBiproductInverses "article.tex" "fnv1a64:3a93b02349b96334" with GapUpperUnipotentBiproductInverses.vocabulary
