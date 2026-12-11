import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Numbers, sequences of numbers, complex analysis and number-theoretic structures: sets and sequences of natural numbers as real ones, the bounding sieve as an object, bivariate polynomials, functions of the maps from a type into the numbers, an argmin estimator of a family of measures, Mellin transforms, primitives and torus integrals.
Regenerate the pin with

    lake exe leanify prepare tests/GapNumbersAnalysis3/article.tex --lean tests/GapNumbersAnalysis3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNumbersAnalysis3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapNumbersAnalysis3 "article.tex" "fnv1a64:a73ad524f82b021a" with GapNumbersAnalysis3.vocabulary
