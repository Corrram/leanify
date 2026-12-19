import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associating the restrictions of a functor to a triple sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumAssociationRestrictions/article.tex --lean tests/GapSumAssociationRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumAssociationRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumAssociationRestrictions "article.tex" "fnv1a64:f12ae70c1592e709" with GapSumAssociationRestrictions.vocabulary
