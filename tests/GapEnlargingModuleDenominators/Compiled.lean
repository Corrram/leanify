import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enlarging the denominator submonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnlargingModuleDenominators/article.tex --lean tests/GapEnlargingModuleDenominators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnlargingModuleDenominators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnlargingModuleDenominators "article.tex" "fnv1a64:e2492a974bdcc70c" with GapEnlargingModuleDenominators.vocabulary
