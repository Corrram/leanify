import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of continuous cohomology.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousCohomologyFunctoriality/article.tex --lean tests/GapContinuousCohomologyFunctoriality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousCohomologyFunctoriality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousCohomologyFunctoriality "article.tex" "fnv1a64:b0f3408f5b66a949" with GapContinuousCohomologyFunctoriality.vocabulary
