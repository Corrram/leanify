import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Euler characteristics with finite support.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteEulerSums/article.tex --lean tests/GapFiniteEulerSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteEulerSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteEulerSums "article.tex" "fnv1a64:03f6082592882b6e" with GapFiniteEulerSums.vocabulary
