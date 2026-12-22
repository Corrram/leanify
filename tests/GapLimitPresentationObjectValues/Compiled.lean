import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects of a limit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitPresentationObjectValues/article.tex --lean tests/GapLimitPresentationObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitPresentationObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitPresentationObjectValues "article.tex" "fnv1a64:6ddf485c2825ff6b" with GapLimitPresentationObjectValues.vocabulary
