import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fiber products and change of base.
Regenerate the pin with

    lake exe leanify prepare tests/GapBaseChangedCharts/article.tex --lean tests/GapBaseChangedCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBaseChangedCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBaseChangedCharts "article.tex" "fnv1a64:18601431f5efa524" with GapBaseChangedCharts.vocabulary
