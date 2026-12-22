import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicity of infinite places.
Regenerate the pin with

    lake exe leanify prepare tests/GapInfinitePlaceWeights/article.tex --lean tests/GapInfinitePlaceWeights/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInfinitePlaceWeights.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInfinitePlaceWeights "article.tex" "fnv1a64:62dfcbe39ad92d7c" with GapInfinitePlaceWeights.vocabulary
