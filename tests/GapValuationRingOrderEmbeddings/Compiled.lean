import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordering valuation rings by their unit groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationRingOrderEmbeddings/article.tex --lean tests/GapValuationRingOrderEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationRingOrderEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationRingOrderEmbeddings "article.tex" "fnv1a64:de93b28e48498c31" with GapValuationRingOrderEmbeddings.vocabulary
