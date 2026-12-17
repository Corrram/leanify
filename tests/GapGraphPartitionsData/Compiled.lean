import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subgraphs and partitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphPartitionsData/article.tex --lean tests/GapGraphPartitionsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphPartitionsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphPartitionsData "article.tex" "fnv1a64:7a4c5339c682b1c0" with GapGraphPartitionsData.vocabulary
