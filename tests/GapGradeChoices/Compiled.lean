import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order gradings and finite intervals.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradeChoices/article.tex --lean tests/GapGradeChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradeChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradeChoices "article.tex" "fnv1a64:55102ffb9a9b4839" with GapGradeChoices.vocabulary
