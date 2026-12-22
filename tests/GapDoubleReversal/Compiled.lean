import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Double reversal of the tensor product.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleReversal/article.tex --lean tests/GapDoubleReversal/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleReversal.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleReversal "article.tex" "fnv1a64:01a2d7be04e1b8ee" with GapDoubleReversal.vocabulary
