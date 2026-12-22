import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The last arrow in a spectral triangle.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralBoundaryComponents/article.tex --lean tests/GapSpectralBoundaryComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralBoundaryComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralBoundaryComponents "article.tex" "fnv1a64:c2b05338c9b2a7d2" with GapSpectralBoundaryComponents.vocabulary
