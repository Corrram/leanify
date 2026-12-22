import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniformity of quotient polynomial functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialQuotients/article.tex --lean tests/GapPolynomialQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialQuotients "article.tex" "fnv1a64:ee0b9c696035abac" with GapPolynomialQuotients.vocabulary
