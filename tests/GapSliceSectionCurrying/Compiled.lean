import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying sections of a slice object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceSectionCurrying/article.tex --lean tests/GapSliceSectionCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceSectionCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceSectionCurrying "article.tex" "fnv1a64:c527b70069aae44f" with GapSliceSectionCurrying.vocabulary
