import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right resolution under the opposite equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightResolutionOppositeObjects/article.tex --lean tests/GapRightResolutionOppositeObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightResolutionOppositeObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightResolutionOppositeObjects "article.tex" "fnv1a64:10109053cdb9070e" with GapRightResolutionOppositeObjects.vocabulary
