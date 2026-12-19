import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The value of the right adjoint constructed using comma categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightCommaAdjointObjectValues/article.tex --lean tests/GapRightCommaAdjointObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightCommaAdjointObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightCommaAdjointObjectValues "article.tex" "fnv1a64:d1854e0a761738da" with GapRightCommaAdjointObjectValues.vocabulary
