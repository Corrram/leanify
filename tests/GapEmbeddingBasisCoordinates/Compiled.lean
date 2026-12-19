import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bases of archimedean embedding spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmbeddingBasisCoordinates/article.tex --lean tests/GapEmbeddingBasisCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmbeddingBasisCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmbeddingBasisCoordinates "article.tex" "fnv1a64:3ae7aff51f642d54" with GapEmbeddingBasisCoordinates.vocabulary
