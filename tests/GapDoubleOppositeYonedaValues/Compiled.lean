import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The double opposite Yoneda comparison acts by reversing the arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleOppositeYonedaValues/article.tex --lean tests/GapDoubleOppositeYonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleOppositeYonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleOppositeYonedaValues "article.tex" "fnv1a64:920b29e6dcc1ea20" with GapDoubleOppositeYonedaValues.vocabulary
