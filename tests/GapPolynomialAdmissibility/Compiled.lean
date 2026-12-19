import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Admissibility over finite fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialAdmissibility/article.tex --lean tests/GapPolynomialAdmissibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialAdmissibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialAdmissibility "article.tex" "fnv1a64:ead51f389aa3f2a7" with GapPolynomialAdmissibility.vocabulary
