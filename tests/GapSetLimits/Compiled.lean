import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits and colimits of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetLimits/article.tex --lean tests/GapSetLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetLimits "article.tex" "fnv1a64:61d187af78e5bae5" with GapSetLimits.vocabulary
