import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The value of the left adjoint constructed using comma categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftCommaAdjointObjectValues/article.tex --lean tests/GapLeftCommaAdjointObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftCommaAdjointObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftCommaAdjointObjectValues "article.tex" "fnv1a64:4781f90f99109454" with GapLeftCommaAdjointObjectValues.vocabulary
