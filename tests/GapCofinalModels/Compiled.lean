import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Final and initial models.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofinalModels/article.tex --lean tests/GapCofinalModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofinalModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofinalModels "article.tex" "fnv1a64:4bf59197df707356" with GapCofinalModels.vocabulary
