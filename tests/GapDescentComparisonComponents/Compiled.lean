import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two choices of descent pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentComparisonComponents/article.tex --lean tests/GapDescentComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentComparisonComponents "article.tex" "fnv1a64:b674554cc599bfa4" with GapDescentComparisonComponents.vocabulary
