import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The product with an initial object is initial.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedProductZeroValues/article.tex --lean tests/GapClosedProductZeroValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedProductZeroValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedProductZeroValues "article.tex" "fnv1a64:746c6b32829188fd" with GapClosedProductZeroValues.vocabulary
