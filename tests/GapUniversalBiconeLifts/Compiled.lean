import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal conditions on binary bicones.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalBiconeLifts/article.tex --lean tests/GapUniversalBiconeLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalBiconeLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalBiconeLifts "article.tex" "fnv1a64:b74c27c3507f30b3" with GapUniversalBiconeLifts.vocabulary
