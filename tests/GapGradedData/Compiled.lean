import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded algebras and algebraic constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedData/article.tex --lean tests/GapGradedData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedData "article.tex" "fnv1a64:c6011b9c00320b70" with GapGradedData.vocabulary
