import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Models of continuous coinduction.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousCoinductionModels/article.tex --lean tests/GapContinuousCoinductionModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousCoinductionModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousCoinductionModels "article.tex" "fnv1a64:fbb6a70b6378f7b0" with GapContinuousCoinductionModels.vocabulary
