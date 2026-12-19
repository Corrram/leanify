import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of the coimage to image comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorialCoimageSquares/article.tex --lean tests/GapFunctorialCoimageSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorialCoimageSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorialCoimageSquares "article.tex" "fnv1a64:5262b6e655413e45" with GapFunctorialCoimageSquares.vocabulary
