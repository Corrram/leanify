import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Walks avoiding deleted edges.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkEdgeRemoval/article.tex --lean tests/GapWalkEdgeRemoval/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkEdgeRemoval.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkEdgeRemoval "article.tex" "fnv1a64:0b5b807abbca7737" with GapWalkEdgeRemoval.vocabulary
