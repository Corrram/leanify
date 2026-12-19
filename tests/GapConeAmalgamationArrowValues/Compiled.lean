import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of the amalgamation corresponding to a cone map.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeAmalgamationArrowValues/article.tex --lean tests/GapConeAmalgamationArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeAmalgamationArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeAmalgamationArrowValues "article.tex" "fnv1a64:72d64fa1fb391a04" with GapConeAmalgamationArrowValues.vocabulary
