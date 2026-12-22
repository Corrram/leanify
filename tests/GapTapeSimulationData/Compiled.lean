import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tape of a simulated configuration.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeSimulationData/article.tex --lean tests/GapTapeSimulationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeSimulationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeSimulationData "article.tex" "fnv1a64:4890baf9bbe8dc1d" with GapTapeSimulationData.vocabulary
