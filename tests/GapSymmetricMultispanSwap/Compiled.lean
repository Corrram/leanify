import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchange of the two projections of a symmetric multispan.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricMultispanSwap/article.tex --lean tests/GapSymmetricMultispanSwap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricMultispanSwap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricMultispanSwap "article.tex" "fnv1a64:e37e42122151cdf6" with GapSymmetricMultispanSwap.vocabulary
