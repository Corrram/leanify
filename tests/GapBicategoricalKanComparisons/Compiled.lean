import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of Kan extensions and lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalKanComparisons/article.tex --lean tests/GapBicategoricalKanComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalKanComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalKanComparisons "article.tex" "fnv1a64:953399c59cfeccf5" with GapBicategoricalKanComparisons.vocabulary
