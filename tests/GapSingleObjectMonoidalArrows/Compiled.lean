import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows in the endomorphism category of a one object bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectMonoidalArrows/article.tex --lean tests/GapSingleObjectMonoidalArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectMonoidalArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectMonoidalArrows "article.tex" "fnv1a64:8a0ca548712595c6" with GapSingleObjectMonoidalArrows.vocabulary
