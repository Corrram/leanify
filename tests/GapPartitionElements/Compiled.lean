import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Locating points in a partition.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionElements/article.tex --lean tests/GapPartitionElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionElements "article.tex" "fnv1a64:2a524728df9f8b76" with GapPartitionElements.vocabulary
