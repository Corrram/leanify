import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complementary embeddings of complex shapes.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplementaryShapeIndices/article.tex --lean tests/GapComplementaryShapeIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplementaryShapeIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplementaryShapeIndices "article.tex" "fnv1a64:0dfe744c6a7c916e" with GapComplementaryShapeIndices.vocabulary
