import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection retracts the diagonal of an internal equivalence relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalRelationDiagonal/article.tex --lean tests/GapInternalRelationDiagonal/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalRelationDiagonal.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalRelationDiagonal "article.tex" "fnv1a64:04fbf8fd1a43378f" with GapInternalRelationDiagonal.vocabulary
