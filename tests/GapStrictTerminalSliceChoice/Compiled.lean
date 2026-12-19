import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The representing point of a restricted coslice.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictTerminalSliceChoice/article.tex --lean tests/GapStrictTerminalSliceChoice/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictTerminalSliceChoice.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictTerminalSliceChoice "article.tex" "fnv1a64:8c54242428a5b981" with GapStrictTerminalSliceChoice.vocabulary
