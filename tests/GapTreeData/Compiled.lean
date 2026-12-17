import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial functors and search trees.
Regenerate the pin with

    lake exe leanify prepare tests/GapTreeData/article.tex --lean tests/GapTreeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTreeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTreeData "article.tex" "fnv1a64:9fc3d0ad1c0a83ce" with GapTreeData.vocabulary
