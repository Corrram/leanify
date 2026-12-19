import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A trivial cofibration lifts against a fibration.
Regenerate the pin with

    lake exe leanify prepare tests/GapModelLiftingImplication/article.tex --lean tests/GapModelLiftingImplication/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModelLiftingImplication.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModelLiftingImplication "article.tex" "fnv1a64:769a4865cc64322b" with GapModelLiftingImplication.vocabulary
