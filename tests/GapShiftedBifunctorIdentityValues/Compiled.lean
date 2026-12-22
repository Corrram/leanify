import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity transformation commutes with shifts in two variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftedBifunctorIdentityValues/article.tex --lean tests/GapShiftedBifunctorIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftedBifunctorIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftedBifunctorIdentityValues "article.tex" "fnv1a64:1cc00e3590500c38" with GapShiftedBifunctorIdentityValues.vocabulary
