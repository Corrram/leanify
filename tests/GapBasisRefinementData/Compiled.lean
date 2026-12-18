import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinement at an intersection of basis elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasisRefinementData/article.tex --lean tests/GapBasisRefinementData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasisRefinementData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasisRefinementData "article.tex" "fnv1a64:1a9efe6168684224" with GapBasisRefinementData.vocabulary
