import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first summand of an associativity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumAssociationFiValues/article.tex --lean tests/GapSumAssociationFiValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumAssociationFiValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumAssociationFiValues "article.tex" "fnv1a64:fb7f46296ca61ab7" with GapSumAssociationFiValues.vocabulary
