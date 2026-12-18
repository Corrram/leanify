import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lower bounds and homotopy components.
Regenerate the pin with

    lake exe leanify prepare tests/GapLowerBoundedComplexes/article.tex --lean tests/GapLowerBoundedComplexes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLowerBoundedComplexes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLowerBoundedComplexes "article.tex" "fnv1a64:affb7bcaa133023f" with GapLowerBoundedComplexes.vocabulary
