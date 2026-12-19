import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The last summand of an associativity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumAssociationLaValues/article.tex --lean tests/GapSumAssociationLaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumAssociationLaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumAssociationLaValues "article.tex" "fnv1a64:0beef9b4924e00c3" with GapSumAssociationLaValues.vocabulary
