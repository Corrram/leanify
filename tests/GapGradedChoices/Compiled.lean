import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded elements and actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedChoices/article.tex --lean tests/GapGradedChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedChoices "article.tex" "fnv1a64:87499b1513879605" with GapGradedChoices.vocabulary
