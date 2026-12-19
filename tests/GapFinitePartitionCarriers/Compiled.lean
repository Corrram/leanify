import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing finite partitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinitePartitionCarriers/article.tex --lean tests/GapFinitePartitionCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinitePartitionCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinitePartitionCarriers "article.tex" "fnv1a64:69601a229c3142f8" with GapFinitePartitionCarriers.vocabulary
