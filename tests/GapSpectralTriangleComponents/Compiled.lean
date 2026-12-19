import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The middle component of a spectral triangle map.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralTriangleComponents/article.tex --lean tests/GapSpectralTriangleComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralTriangleComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralTriangleComponents "article.tex" "fnv1a64:b5ea094e10502585" with GapSpectralTriangleComponents.vocabulary
