import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pushout square of the first reflection step.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalReflectionPushoutValues/article.tex --lean tests/GapOrthogonalReflectionPushoutValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalReflectionPushoutValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalReflectionPushoutValues "article.tex" "fnv1a64:94c63d0ba5987ef5" with GapOrthogonalReflectionPushoutValues.vocabulary
