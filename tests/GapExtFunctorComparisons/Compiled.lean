import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Applying Ext to a morphism in its second variable.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtFunctorComparisons/article.tex --lean tests/GapExtFunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtFunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtFunctorComparisons "article.tex" "fnv1a64:b6ff248eca2cab83" with GapExtFunctorComparisons.vocabulary
