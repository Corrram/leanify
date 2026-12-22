import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rebuilding well founded trees.
Regenerate the pin with

    lake exe leanify prepare tests/GapTreeReconstruction/article.tex --lean tests/GapTreeReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTreeReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTreeReconstruction "article.tex" "fnv1a64:26c3e6d526336ace" with GapTreeReconstruction.vocabulary
