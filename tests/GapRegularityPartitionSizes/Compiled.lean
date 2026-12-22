import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equitable refinement and witness counts.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularityPartitionSizes/article.tex --lean tests/GapRegularityPartitionSizes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularityPartitionSizes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularityPartitionSizes "article.tex" "fnv1a64:801efbe82bf93380" with GapRegularityPartitionSizes.vocabulary
