import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives of indexed partition blocks.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionRepresentativeData/article.tex --lean tests/GapPartitionRepresentativeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionRepresentativeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionRepresentativeData "article.tex" "fnv1a64:94ba397679a000ce" with GapPartitionRepresentativeData.vocabulary
