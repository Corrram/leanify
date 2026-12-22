import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial coordinates of sparse vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseVectors/article.tex --lean tests/GapSparseVectors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseVectors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseVectors "article.tex" "fnv1a64:6e92c3cf19a280b6" with GapSparseVectors.vocabulary
