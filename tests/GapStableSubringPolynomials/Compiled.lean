import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomials over an invariant subring.
Regenerate the pin with

    lake exe leanify prepare tests/GapStableSubringPolynomials/article.tex --lean tests/GapStableSubringPolynomials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStableSubringPolynomials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStableSubringPolynomials "article.tex" "fnv1a64:cca2b3b1ae57a7c8" with GapStableSubringPolynomials.vocabulary
