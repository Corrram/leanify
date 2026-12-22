import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A covering presieve admits a covering refinement along any base map.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverageRefinementExistence/article.tex --lean tests/GapCoverageRefinementExistence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverageRefinementExistence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverageRefinementExistence "article.tex" "fnv1a64:dfff2a6ed5b1c564" with GapCoverageRefinementExistence.vocabulary
