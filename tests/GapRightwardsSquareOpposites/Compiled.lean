import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Opposition interchanges rightwards and downwards factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightwardsSquareOpposites/article.tex --lean tests/GapRightwardsSquareOpposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightwardsSquareOpposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightwardsSquareOpposites "article.tex" "fnv1a64:ef269a6b66b47f65" with GapRightwardsSquareOpposites.vocabulary
