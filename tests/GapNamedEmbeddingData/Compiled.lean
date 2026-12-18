import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings in a language with new constants.
Regenerate the pin with

    lake exe leanify prepare tests/GapNamedEmbeddingData/article.tex --lean tests/GapNamedEmbeddingData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNamedEmbeddingData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNamedEmbeddingData "article.tex" "fnv1a64:80c4ff7c45979c89" with GapNamedEmbeddingData.vocabulary
