import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second relation leg under refinement.
Regenerate the pin with

    lake exe leanify prepare tests/GapRefinedCoverRelationLegs/article.tex --lean tests/GapRefinedCoverRelationLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRefinedCoverRelationLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRefinedCoverRelationLegs "article.tex" "fnv1a64:ad89683787354803" with GapRefinedCoverRelationLegs.vocabulary
