import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tree presentations of natural numbers.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnaryTreeData/article.tex --lean tests/GapUnaryTreeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnaryTreeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnaryTreeData "article.tex" "fnv1a64:1c006992f766dfcb" with GapUnaryTreeData.vocabulary
