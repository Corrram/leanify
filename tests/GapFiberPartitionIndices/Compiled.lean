import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partitions into fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberPartitionIndices/article.tex --lean tests/GapFiberPartitionIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberPartitionIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberPartitionIndices "article.tex" "fnv1a64:a0e82d449dd0a72f" with GapFiberPartitionIndices.vocabulary
