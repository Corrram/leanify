import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Valuation ideals of rational function fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalFunctionValuationIdeals/article.tex --lean tests/GapRationalFunctionValuationIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalFunctionValuationIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalFunctionValuationIdeals "article.tex" "fnv1a64:ee71e12a8934c11d" with GapRationalFunctionValuationIdeals.vocabulary
