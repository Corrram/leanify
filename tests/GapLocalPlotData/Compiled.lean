import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Open domains and the D-topology.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalPlotData/article.tex --lean tests/GapLocalPlotData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalPlotData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalPlotData "article.tex" "fnv1a64:eaf83b9935e7f4d6" with GapLocalPlotData.vocabulary
