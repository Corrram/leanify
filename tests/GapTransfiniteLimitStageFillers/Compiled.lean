import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The filler at a limit stage of transfinite lifting.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteLimitStageFillers/article.tex --lean tests/GapTransfiniteLimitStageFillers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteLimitStageFillers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteLimitStageFillers "article.tex" "fnv1a64:b635a116c8bf1b67" with GapTransfiniteLimitStageFillers.vocabulary
