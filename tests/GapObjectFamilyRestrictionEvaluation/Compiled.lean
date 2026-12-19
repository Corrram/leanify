import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a compatible family indexed by objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectFamilyRestrictionEvaluation/article.tex --lean tests/GapObjectFamilyRestrictionEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectFamilyRestrictionEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectFamilyRestrictionEvaluation "article.tex" "fnv1a64:14df2dd9116647e8" with GapObjectFamilyRestrictionEvaluation.vocabulary
