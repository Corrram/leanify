import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse lower triangular shear of a biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapLowerUnipotentBiproductInverses/article.tex --lean tests/GapLowerUnipotentBiproductInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLowerUnipotentBiproductInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLowerUnipotentBiproductInverses "article.tex" "fnv1a64:1925a321c2de58b9" with GapLowerUnipotentBiproductInverses.vocabulary
