import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial spectra and affine spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialSpaceSpectra/article.tex --lean tests/GapPolynomialSpaceSpectra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialSpaceSpectra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialSpaceSpectra "article.tex" "fnv1a64:8b44e2619d80745f" with GapPolynomialSpaceSpectra.vocabulary
