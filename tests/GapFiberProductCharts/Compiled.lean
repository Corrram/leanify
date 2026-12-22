import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Charts on the glued fiber product.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberProductCharts/article.tex --lean tests/GapFiberProductCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberProductCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberProductCharts "article.tex" "fnv1a64:1e72d167df9a4bad" with GapFiberProductCharts.vocabulary
