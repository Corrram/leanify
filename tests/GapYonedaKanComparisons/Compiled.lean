import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left Kan extension of representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaKanComparisons/article.tex --lean tests/GapYonedaKanComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaKanComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaKanComparisons "article.tex" "fnv1a64:dc5830b38c05b008" with GapYonedaKanComparisons.vocabulary
