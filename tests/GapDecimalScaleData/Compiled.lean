import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exact values of decimal measurements.
Regenerate the pin with

    lake exe leanify prepare tests/GapDecimalScaleData/article.tex --lean tests/GapDecimalScaleData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDecimalScaleData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDecimalScaleData "article.tex" "fnv1a64:7ae949e11f0f0e65" with GapDecimalScaleData.vocabulary
