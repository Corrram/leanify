import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cones of composable maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeCompositions/article.tex --lean tests/GapConeCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeCompositions "article.tex" "fnv1a64:c81a0c478e4c606b" with GapConeCompositions.vocabulary
