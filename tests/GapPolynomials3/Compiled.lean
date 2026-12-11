import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): polynomials over a ring: the product over the primitive roots of unity, Hilbert and pre-Hilbert polynomials, the Newton step, separable contractions, trinomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomials3/article.tex --lean tests/GapPolynomials3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomials3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomials3 "article.tex" "fnv1a64:6a2686bdc2114f67" with GapPolynomials3.vocabulary
