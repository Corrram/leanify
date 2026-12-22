import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the pointwise left Kan extension comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanLimitLegs/article.tex --lean tests/GapLeftKanLimitLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanLimitLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanLimitLegs "article.tex" "fnv1a64:8252a76285037fd7" with GapLeftKanLimitLegs.vocabulary
