import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison from an image to a mono factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageEmbeddingComparison/article.tex --lean tests/GapImageEmbeddingComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageEmbeddingComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageEmbeddingComparison "article.tex" "fnv1a64:3aacf3924863bb2d" with GapImageEmbeddingComparison.vocabulary
