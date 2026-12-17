import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit and tensor comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorStructures/article.tex --lean tests/GapTensorStructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorStructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorStructures "article.tex" "fnv1a64:b50ae7b046ecddbf" with GapTensorStructures.vocabulary
