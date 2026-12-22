import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cohomology classes of the Hom complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapCohomologyClassArrows/article.tex --lean tests/GapCohomologyClassArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCohomologyClassArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCohomologyClassArrows "article.tex" "fnv1a64:f120249b25c364cb" with GapCohomologyClassArrows.vocabulary
