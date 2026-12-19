import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Group cohomology and resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationCohomologyModels/article.tex --lean tests/GapRepresentationCohomologyModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationCohomologyModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationCohomologyModels "article.tex" "fnv1a64:9de276a7c83ca242" with GapRepresentationCohomologyModels.vocabulary
