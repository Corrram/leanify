import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings in towers of splitting fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplittingEmbeddingTowers/article.tex --lean tests/GapSplittingEmbeddingTowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplittingEmbeddingTowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplittingEmbeddingTowers "article.tex" "fnv1a64:41a05678d9b20190" with GapSplittingEmbeddingTowers.vocabulary
