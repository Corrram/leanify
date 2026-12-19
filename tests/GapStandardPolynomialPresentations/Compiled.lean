import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical polynomial presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapStandardPolynomialPresentations/article.tex --lean tests/GapStandardPolynomialPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStandardPolynomialPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStandardPolynomialPresentations "article.tex" "fnv1a64:36408708408d623e" with GapStandardPolynomialPresentations.vocabulary
