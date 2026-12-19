import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariance and level data.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvariantFunctionsAndSieveLevels/article.tex --lean tests/GapInvariantFunctionsAndSieveLevels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvariantFunctionsAndSieveLevels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvariantFunctionsAndSieveLevels "article.tex" "fnv1a64:3408c03901d732c3" with GapInvariantFunctionsAndSieveLevels.vocabulary
