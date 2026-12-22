import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right boundary case of a bifunctor pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutRightBoundaryValues/article.tex --lean tests/GapPushoutRightBoundaryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutRightBoundaryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutRightBoundaryValues "article.tex" "fnv1a64:a2aa9cff43ea3f9a" with GapPushoutRightBoundaryValues.vocabulary
