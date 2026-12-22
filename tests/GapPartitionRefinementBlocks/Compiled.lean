import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinement and transport of blocks.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionRefinementBlocks/article.tex --lean tests/GapPartitionRefinementBlocks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionRefinementBlocks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionRefinementBlocks "article.tex" "fnv1a64:bb8131c78cfa2622" with GapPartitionRefinementBlocks.vocabulary
