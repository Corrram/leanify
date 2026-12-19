import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine pullbacks and convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupSchemeAffineCharts/article.tex --lean tests/GapGroupSchemeAffineCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupSchemeAffineCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupSchemeAffineCharts "article.tex" "fnv1a64:95f20fe8959bc74d" with GapGroupSchemeAffineCharts.vocabulary
