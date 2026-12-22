import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terms at the boundary of truncation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainBoundaryTerms/article.tex --lean tests/GapCochainBoundaryTerms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainBoundaryTerms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainBoundaryTerms "article.tex" "fnv1a64:f292f7b1c3f133f2" with GapCochainBoundaryTerms.vocabulary
