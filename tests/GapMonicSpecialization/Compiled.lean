import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal monic polynomials and their specializations.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonicSpecialization/article.tex --lean tests/GapMonicSpecialization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonicSpecialization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonicSpecialization "article.tex" "fnv1a64:0a0d88940cddf047" with GapMonicSpecialization.vocabulary
