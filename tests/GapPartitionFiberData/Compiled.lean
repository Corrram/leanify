import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibres of a map.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionFiberData/article.tex --lean tests/GapPartitionFiberData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionFiberData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionFiberData "article.tex" "fnv1a64:6b64390ba8b81e60" with GapPartitionFiberData.vocabulary
