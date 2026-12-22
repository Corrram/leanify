import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The label of an action groupoid arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionArrowLabels/article.tex --lean tests/GapActionArrowLabels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionArrowLabels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionArrowLabels "article.tex" "fnv1a64:7934d061439c1d15" with GapActionArrowLabels.vocabulary
