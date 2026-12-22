import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coimage and image under an exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactFunctorArrowComparisons/article.tex --lean tests/GapExactFunctorArrowComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactFunctorArrowComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactFunctorArrowComparisons "article.tex" "fnv1a64:7146519815c4f6aa" with GapExactFunctorArrowComparisons.vocabulary
