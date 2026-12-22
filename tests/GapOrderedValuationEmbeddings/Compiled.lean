import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order embeddings from rank one valuations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedValuationEmbeddings/article.tex --lean tests/GapOrderedValuationEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedValuationEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedValuationEmbeddings "article.tex" "fnv1a64:8685c7d9379fa7e7" with GapOrderedValuationEmbeddings.vocabulary
