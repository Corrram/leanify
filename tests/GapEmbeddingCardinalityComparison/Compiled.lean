import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of embedding sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmbeddingCardinalityComparison/article.tex --lean tests/GapEmbeddingCardinalityComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmbeddingCardinalityComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmbeddingCardinalityComparison "article.tex" "fnv1a64:517b54b2df8925b0" with GapEmbeddingCardinalityComparison.vocabulary
