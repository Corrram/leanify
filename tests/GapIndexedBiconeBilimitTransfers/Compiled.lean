import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a bilimit to the indexed presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedBiconeBilimitTransfers/article.tex --lean tests/GapIndexedBiconeBilimitTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedBiconeBilimitTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedBiconeBilimitTransfers "article.tex" "fnv1a64:76a9c833d3bbd1f5" with GapIndexedBiconeBilimitTransfers.vocabulary
