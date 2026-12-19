import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial coefficients and iterated derivatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialSequences/article.tex --lean tests/GapPolynomialSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialSequences "article.tex" "fnv1a64:b7527855697fc16b" with GapPolynomialSequences.vocabulary
