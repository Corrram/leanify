import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a homotopy of hypercover maps on its first boundary.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverHomotopyRestriction/article.tex --lean tests/GapHypercoverHomotopyRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverHomotopyRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverHomotopyRestriction "article.tex" "fnv1a64:5ae8d3220f90a47e" with GapHypercoverHomotopyRestriction.vocabulary
