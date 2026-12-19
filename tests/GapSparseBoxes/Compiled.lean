import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Boxes of finitely supported sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseBoxes/article.tex --lean tests/GapSparseBoxes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseBoxes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseBoxes "article.tex" "fnv1a64:62b22aeefff1b14e" with GapSparseBoxes.vocabulary
