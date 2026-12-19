import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The indexing map of pullback symmetry.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverPullbackSymmetry/article.tex --lean tests/GapPrecoverPullbackSymmetry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverPullbackSymmetry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverPullbackSymmetry "article.tex" "fnv1a64:77109dc2cb7de02c" with GapPrecoverPullbackSymmetry.vocabulary
