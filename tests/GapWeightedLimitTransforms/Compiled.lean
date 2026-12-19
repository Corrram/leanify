import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The map on weighted limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedLimitTransforms/article.tex --lean tests/GapWeightedLimitTransforms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedLimitTransforms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedLimitTransforms "article.tex" "fnv1a64:6705babf2be276c9" with GapWeightedLimitTransforms.vocabulary
