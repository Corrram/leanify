import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering points of a fiber product.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberProductPointPairs/article.tex --lean tests/GapFiberProductPointPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberProductPointPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberProductPointPairs "article.tex" "fnv1a64:427aa5e51ac67a4b" with GapFiberProductPointPairs.vocabulary
