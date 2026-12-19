import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction from coefficient tensors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoefficientReconstructions/article.tex --lean tests/GapCoefficientReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoefficientReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoefficientReconstructions "article.tex" "fnv1a64:ef8d3c7e1e908dd6" with GapCoefficientReconstructions.vocabulary
