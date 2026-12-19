import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residue fields at polynomial extensions of primes.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialResidueTransport/article.tex --lean tests/GapPolynomialResidueTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialResidueTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialResidueTransport "article.tex" "fnv1a64:be163e7ba12e28a9" with GapPolynomialResidueTransport.vocabulary
