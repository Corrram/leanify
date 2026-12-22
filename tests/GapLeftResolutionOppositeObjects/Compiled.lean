import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left resolution under the opposite equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftResolutionOppositeObjects/article.tex --lean tests/GapLeftResolutionOppositeObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftResolutionOppositeObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftResolutionOppositeObjects "article.tex" "fnv1a64:90b348e3e96a0cf1" with GapLeftResolutionOppositeObjects.vocabulary
