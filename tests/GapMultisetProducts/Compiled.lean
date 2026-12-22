import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products counted with repetition.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultisetProducts/article.tex --lean tests/GapMultisetProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultisetProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultisetProducts "article.tex" "fnv1a64:d09c307e977fc78a" with GapMultisetProducts.vocabulary
