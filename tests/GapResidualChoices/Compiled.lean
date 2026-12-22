import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residuation and Kleene operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidualChoices/article.tex --lean tests/GapResidualChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidualChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidualChoices "article.tex" "fnv1a64:57938159d75271ed" with GapResidualChoices.vocabulary
