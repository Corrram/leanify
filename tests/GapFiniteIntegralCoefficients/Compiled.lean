import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free abelian groups and finite integral coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteIntegralCoefficients/article.tex --lean tests/GapFiniteIntegralCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteIntegralCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteIntegralCoefficients "article.tex" "fnv1a64:2e73fe280c81d77c" with GapFiniteIntegralCoefficients.vocabulary
