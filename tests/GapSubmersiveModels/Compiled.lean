import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descending submersive presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmersiveModels/article.tex --lean tests/GapSubmersiveModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmersiveModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmersiveModels "article.tex" "fnv1a64:a3508257626af917" with GapSubmersiveModels.vocabulary
