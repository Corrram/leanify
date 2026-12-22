import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left restriction of a functor assembled on a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinFunctorLeftComponentValues/article.tex --lean tests/GapJoinFunctorLeftComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinFunctorLeftComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinFunctorLeftComponentValues "article.tex" "fnv1a64:3ba3b762722c3741" with GapJoinFunctorLeftComponentValues.vocabulary
