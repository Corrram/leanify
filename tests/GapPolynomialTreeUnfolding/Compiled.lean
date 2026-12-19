import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Corecursion and bisimulation on polynomial trees.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialTreeUnfolding/article.tex --lean tests/GapPolynomialTreeUnfolding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialTreeUnfolding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialTreeUnfolding "article.tex" "fnv1a64:6fd2e8c1d9fd6c10" with GapPolynomialTreeUnfolding.vocabulary
