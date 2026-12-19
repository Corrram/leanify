import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Positive parts and their multiplicities.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionMultiplicities/article.tex --lean tests/GapPartitionMultiplicities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionMultiplicities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionMultiplicities "article.tex" "fnv1a64:ec7a3e6a0cf0189e" with GapPartitionMultiplicities.vocabulary
