import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inductive trees of multivariate polynomial functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapManySortedTreeData/article.tex --lean tests/GapManySortedTreeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapManySortedTreeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapManySortedTreeData "article.tex" "fnv1a64:830f7f2fb1bd4b23" with GapManySortedTreeData.vocabulary
