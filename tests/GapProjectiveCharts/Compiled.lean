import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Standard opens in projective spectra.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveCharts/article.tex --lean tests/GapProjectiveCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveCharts "article.tex" "fnv1a64:283bcb3aca816c9f" with GapProjectiveCharts.vocabulary
