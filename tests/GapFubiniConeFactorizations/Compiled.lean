import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through iterated limits and colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapFubiniConeFactorizations/article.tex --lean tests/GapFubiniConeFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFubiniConeFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFubiniConeFactorizations "article.tex" "fnv1a64:a63c8f8b4cea4736" with GapFubiniConeFactorizations.vocabulary
