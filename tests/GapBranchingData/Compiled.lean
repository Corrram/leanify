import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families of types and labelled trees.
Regenerate the pin with

    lake exe leanify prepare tests/GapBranchingData/article.tex --lean tests/GapBranchingData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBranchingData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBranchingData "article.tex" "fnv1a64:ecf306c5cce7d0dd" with GapBranchingData.vocabulary
