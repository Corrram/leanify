import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension of complexes and evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedComplexComparisonMaps/article.tex --lean tests/GapExtendedComplexComparisonMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedComplexComparisonMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedComplexComparisonMaps "article.tex" "fnv1a64:85d43c0b7ec980d6" with GapExtendedComplexComparisonMaps.vocabulary
