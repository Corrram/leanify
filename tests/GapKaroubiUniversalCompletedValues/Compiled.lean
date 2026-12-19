import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal extension to the completed target.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiUniversalCompletedValues/article.tex --lean tests/GapKaroubiUniversalCompletedValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiUniversalCompletedValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiUniversalCompletedValues "article.tex" "fnv1a64:7c94244dfee3d8f5" with GapKaroubiUniversalCompletedValues.vocabulary
