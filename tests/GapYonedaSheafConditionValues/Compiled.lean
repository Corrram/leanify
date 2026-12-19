import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Yoneda form of the sheaf condition.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaSheafConditionValues/article.tex --lean tests/GapYonedaSheafConditionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaSheafConditionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaSheafConditionValues "article.tex" "fnv1a64:ce254172de54c1d2" with GapYonedaSheafConditionValues.vocabulary
