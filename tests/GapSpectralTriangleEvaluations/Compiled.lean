import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the spectral triangle.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralTriangleEvaluations/article.tex --lean tests/GapSpectralTriangleEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralTriangleEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralTriangleEvaluations "article.tex" "fnv1a64:a371511549a16a0f" with GapSpectralTriangleEvaluations.vocabulary
