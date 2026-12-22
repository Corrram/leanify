import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteComparisons/article.tex --lean tests/GapConcreteComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteComparisons "article.tex" "fnv1a64:09e4f936d943cd6d" with GapConcreteComparisons.vocabulary
