import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binomial expansions and first nonzero coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesCoefficients/article.tex --lean tests/GapSeriesCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesCoefficients "article.tex" "fnv1a64:b70116b0471b0fe2" with GapSeriesCoefficients.vocabulary
