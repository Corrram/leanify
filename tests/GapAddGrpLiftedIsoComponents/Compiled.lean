import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the isomorphism induced on additive group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddGrpLiftedIsoComponents/article.tex --lean tests/GapAddGrpLiftedIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddGrpLiftedIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddGrpLiftedIsoComponents "article.tex" "fnv1a64:731949dcf1d66558" with GapAddGrpLiftedIsoComponents.vocabulary
