import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right restriction of a functor assembled on a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinFunctorRightComponentValues/article.tex --lean tests/GapJoinFunctorRightComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinFunctorRightComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinFunctorRightComponentValues "article.tex" "fnv1a64:f8ee6024597a7e10" with GapJoinFunctorRightComponentValues.vocabulary
