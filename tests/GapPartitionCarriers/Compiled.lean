import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Independent families and partitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionCarriers/article.tex --lean tests/GapPartitionCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionCarriers "article.tex" "fnv1a64:c3c258c9cd973aad" with GapPartitionCarriers.vocabulary
