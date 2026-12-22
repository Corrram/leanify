import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The parent of a vertex is an ancestor of that vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootedAncestorPredecessor/article.tex --lean tests/GapRootedAncestorPredecessor/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootedAncestorPredecessor.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootedAncestorPredecessor "article.tex" "fnv1a64:ab1b54f8029a4944" with GapRootedAncestorPredecessor.vocabulary
