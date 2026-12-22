import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings of disjoint unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointEmbeddingRestrictions/article.tex --lean tests/GapDisjointEmbeddingRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointEmbeddingRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointEmbeddingRestrictions "article.tex" "fnv1a64:c266808487b0447f" with GapDisjointEmbeddingRestrictions.vocabulary
