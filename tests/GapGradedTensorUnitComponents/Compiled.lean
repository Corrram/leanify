import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the graded tensor unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTensorUnitComponents/article.tex --lean tests/GapGradedTensorUnitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTensorUnitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTensorUnitComponents "article.tex" "fnv1a64:f84ce6aff8402d07" with GapGradedTensorUnitComponents.vocabulary
