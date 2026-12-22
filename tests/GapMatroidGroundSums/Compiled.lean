import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ground sets of direct sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatroidGroundSums/article.tex --lean tests/GapMatroidGroundSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatroidGroundSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatroidGroundSums "article.tex" "fnv1a64:d5b9ed76b8c4eb9e" with GapMatroidGroundSums.vocabulary
