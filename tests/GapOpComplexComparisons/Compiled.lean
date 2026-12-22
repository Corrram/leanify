import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Passing to opposite complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpComplexComparisons/article.tex --lean tests/GapOpComplexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpComplexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpComplexComparisons "article.tex" "fnv1a64:16d1fb913b2ee83c" with GapOpComplexComparisons.vocabulary
