import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing cyclotomic extensions of the same field.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclotomicModels/article.tex --lean tests/GapCyclotomicModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclotomicModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclotomicModels "article.tex" "fnv1a64:4f972a415ae8235d" with GapCyclotomicModels.vocabulary
