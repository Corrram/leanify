import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coefficients and weighted degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedMonomials/article.tex --lean tests/GapWeightedMonomials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedMonomials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedMonomials "article.tex" "fnv1a64:e53638cff8f523fc" with GapWeightedMonomials.vocabulary
