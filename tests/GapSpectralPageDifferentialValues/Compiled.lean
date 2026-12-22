import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials of the page of a spectral object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageDifferentialValues/article.tex --lean tests/GapSpectralPageDifferentialValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageDifferentialValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageDifferentialValues "article.tex" "fnv1a64:e88ec8e7cc5c5c5a" with GapSpectralPageDifferentialValues.vocabulary
