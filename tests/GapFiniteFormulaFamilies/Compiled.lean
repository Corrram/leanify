import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite conjunctions and disjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteFormulaFamilies/article.tex --lean tests/GapFiniteFormulaFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteFormulaFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteFormulaFamilies "article.tex" "fnv1a64:c89ccaead174f110" with GapFiniteFormulaFamilies.vocabulary
