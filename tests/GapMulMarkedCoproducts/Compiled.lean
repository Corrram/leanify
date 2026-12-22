import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport in coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulMarkedCoproducts/article.tex --lean tests/GapMulMarkedCoproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulMarkedCoproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulMarkedCoproducts "article.tex" "fnv1a64:2c5f4661e84cf724" with GapMulMarkedCoproducts.vocabulary
