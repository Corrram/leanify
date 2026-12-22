import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ghost components and Frobenius.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittComparisonEquivalences/article.tex --lean tests/GapWittComparisonEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittComparisonEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittComparisonEquivalences "article.tex" "fnv1a64:ba19a6ec30aaae61" with GapWittComparisonEquivalences.vocabulary
