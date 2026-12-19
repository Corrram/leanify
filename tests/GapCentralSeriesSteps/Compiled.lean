import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Central series and transfer.
Regenerate the pin with

    lake exe leanify prepare tests/GapCentralSeriesSteps/article.tex --lean tests/GapCentralSeriesSteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCentralSeriesSteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCentralSeriesSteps "article.tex" "fnv1a64:13e1222ea5542b89" with GapCentralSeriesSteps.vocabulary
