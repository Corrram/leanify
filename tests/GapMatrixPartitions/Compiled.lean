import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Joining and partitioning rectangular arrays.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixPartitions/article.tex --lean tests/GapMatrixPartitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixPartitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixPartitions "article.tex" "fnv1a64:65512f4c678c0ba4" with GapMatrixPartitions.vocabulary
