import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order embeddings and directed unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderEmbeddingUnions/article.tex --lean tests/GapOrderEmbeddingUnions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderEmbeddingUnions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderEmbeddingUnions "article.tex" "fnv1a64:f892ef209cdf97b0" with GapOrderEmbeddingUnions.vocabulary
