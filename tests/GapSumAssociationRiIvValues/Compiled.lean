import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right inverse summand of an associativity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumAssociationRiIvValues/article.tex --lean tests/GapSumAssociationRiIvValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumAssociationRiIvValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumAssociationRiIvValues "article.tex" "fnv1a64:0d1da101b872982b" with GapSumAssociationRiIvValues.vocabulary
