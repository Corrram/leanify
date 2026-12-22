import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings and families over fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmbeddingPresentations/article.tex --lean tests/GapEmbeddingPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmbeddingPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmbeddingPresentations "article.tex" "fnv1a64:caa571c3b20e322a" with GapEmbeddingPresentations.vocabulary
