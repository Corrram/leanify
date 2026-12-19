import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise rewriting of Cauchy sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapCauchyFormulaChanges/article.tex --lean tests/GapCauchyFormulaChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCauchyFormulaChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCauchyFormulaChanges "article.tex" "fnv1a64:916a14f6aea2da42" with GapCauchyFormulaChanges.vocabulary
