import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second argument of a curried functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedSecondArrowValues/article.tex --lean tests/GapCurriedSecondArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedSecondArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedSecondArrowValues "article.tex" "fnv1a64:d7f8fa6090fc5f12" with GapCurriedSecondArrowValues.vocabulary
