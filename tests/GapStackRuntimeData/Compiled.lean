import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Time bounds for machines on encoded inputs.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackRuntimeData/article.tex --lean tests/GapStackRuntimeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackRuntimeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackRuntimeData "article.tex" "fnv1a64:e2095b8b43831685" with GapStackRuntimeData.vocabulary
