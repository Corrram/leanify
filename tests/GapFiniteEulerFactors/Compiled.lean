import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Euler products of arithmetic functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteEulerFactors/article.tex --lean tests/GapFiniteEulerFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteEulerFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteEulerFactors "article.tex" "fnv1a64:479e5f52cbd225e4" with GapFiniteEulerFactors.vocabulary
