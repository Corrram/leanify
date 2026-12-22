import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weighted cone comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedConeIdentities/article.tex --lean tests/GapWeightedConeIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedConeIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedConeIdentities "article.tex" "fnv1a64:8524812e2be9a217" with GapWeightedConeIdentities.vocabulary
