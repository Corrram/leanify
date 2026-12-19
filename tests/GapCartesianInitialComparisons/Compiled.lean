import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial objects in cartesian closed categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianInitialComparisons/article.tex --lean tests/GapCartesianInitialComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianInitialComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianInitialComparisons "article.tex" "fnv1a64:eec4d02c6f077731" with GapCartesianInitialComparisons.vocabulary
