import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of homotopy equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveHomotopyEquivImages/article.tex --lean tests/GapAdditiveHomotopyEquivImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveHomotopyEquivImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveHomotopyEquivImages "article.tex" "fnv1a64:d13035040eabbb94" with GapAdditiveHomotopyEquivImages.vocabulary
