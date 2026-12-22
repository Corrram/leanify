import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal objects in cone categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeUniversalEquivalences/article.tex --lean tests/GapConeUniversalEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeUniversalEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeUniversalEquivalences "article.tex" "fnv1a64:472add711d79c6da" with GapConeUniversalEquivalences.vocabulary
