import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition boundaries and Dyck words.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundaryAndPathPresentations/article.tex --lean tests/GapBoundaryAndPathPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundaryAndPathPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundaryAndPathPresentations "article.tex" "fnv1a64:ecbd620dd70213f8" with GapBoundaryAndPathPresentations.vocabulary
