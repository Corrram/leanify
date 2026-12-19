import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversal of products in a free algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeAlgebraWordReversal/article.tex --lean tests/GapFreeAlgebraWordReversal/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeAlgebraWordReversal.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeAlgebraWordReversal "article.tex" "fnv1a64:1d26eb7f670e237c" with GapFreeAlgebraWordReversal.vocabulary
