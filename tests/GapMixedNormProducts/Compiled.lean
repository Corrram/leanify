import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Logarithms of mixed products.
Regenerate the pin with

    lake exe leanify prepare tests/GapMixedNormProducts/article.tex --lean tests/GapMixedNormProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMixedNormProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMixedNormProducts "article.tex" "fnv1a64:656cd3dcedda2539" with GapMixedNormProducts.vocabulary
