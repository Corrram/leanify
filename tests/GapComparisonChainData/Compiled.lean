import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Combining comparison signs.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonChainData/article.tex --lean tests/GapComparisonChainData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonChainData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonChainData "article.tex" "fnv1a64:410435921d37b00b" with GapComparisonChainData.vocabulary
