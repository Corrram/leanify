import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for restriction of algebras under composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadCompositionAlgebraComparisons/article.tex --lean tests/GapMonadCompositionAlgebraComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadCompositionAlgebraComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadCompositionAlgebraComparisons "article.tex" "fnv1a64:0f712682117f1409" with GapMonadCompositionAlgebraComparisons.vocabulary
