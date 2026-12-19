import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quadrant bounds for a spectral object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralQuadrantSupport/article.tex --lean tests/GapSpectralQuadrantSupport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralQuadrantSupport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralQuadrantSupport "article.tex" "fnv1a64:6b8d401fbcd96e54" with GapSpectralQuadrantSupport.vocabulary
