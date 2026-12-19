import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vanishing of divided powers on nilpotent ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapNilpotentDividedPowers/article.tex --lean tests/GapNilpotentDividedPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNilpotentDividedPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNilpotentDividedPowers "article.tex" "fnv1a64:14004363632a44b5" with GapNilpotentDividedPowers.vocabulary
