import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of algebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorPairings/article.tex --lean tests/GapTensorPairings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorPairings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorPairings "article.tex" "fnv1a64:0593c455fbc92bf0" with GapTensorPairings.vocabulary
