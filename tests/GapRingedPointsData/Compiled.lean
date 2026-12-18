import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Points of spaces with a structure sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingedPointsData/article.tex --lean tests/GapRingedPointsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingedPointsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingedPointsData "article.tex" "fnv1a64:737ce9fd0e170806" with GapRingedPointsData.vocabulary
