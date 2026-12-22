import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition preserves the elements of the fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecompositionElementValues/article.tex --lean tests/GapPrecompositionElementValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecompositionElementValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecompositionElementValues "article.tex" "fnv1a64:9f68c240d8d45adc" with GapPrecompositionElementValues.vocabulary
