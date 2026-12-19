import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine charts and stalks of a projective spectrum.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveSpectrumLocalData/article.tex --lean tests/GapProjectiveSpectrumLocalData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveSpectrumLocalData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveSpectrumLocalData "article.tex" "fnv1a64:b54626a8d0c37907" with GapProjectiveSpectrumLocalData.vocabulary
