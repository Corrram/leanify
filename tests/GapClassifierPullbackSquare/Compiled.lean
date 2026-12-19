import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The truth square of the reconstructed subobject classifier is a pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassifierPullbackSquare/article.tex --lean tests/GapClassifierPullbackSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassifierPullbackSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassifierPullbackSquare "article.tex" "fnv1a64:469ee13f2244c630" with GapClassifierPullbackSquare.vocabulary
