import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Separating one coordinate.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistinguishedRingProducts/article.tex --lean tests/GapDistinguishedRingProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistinguishedRingProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistinguishedRingProducts "article.tex" "fnv1a64:b55915e82094e188" with GapDistinguishedRingProducts.vocabulary
