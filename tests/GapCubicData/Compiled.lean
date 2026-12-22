import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cubic coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapCubicData/article.tex --lean tests/GapCubicData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCubicData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCubicData "article.tex" "fnv1a64:bea0cf9f7eaeae66" with GapCubicData.vocabulary
