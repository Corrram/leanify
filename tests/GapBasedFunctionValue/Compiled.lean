import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A pointed map takes the source point to the target point.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedFunctionValue/article.tex --lean tests/GapBasedFunctionValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedFunctionValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedFunctionValue "article.tex" "fnv1a64:a603f4238e3b8c97" with GapBasedFunctionValue.vocabulary
