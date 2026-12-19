import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Continuous intertwining maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousIntertwinerIdentities/article.tex --lean tests/GapContinuousIntertwinerIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousIntertwinerIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousIntertwinerIdentities "article.tex" "fnv1a64:8cdddda0d5ea8c80" with GapContinuousIntertwinerIdentities.vocabulary
