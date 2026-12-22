import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The representing point of a coslice at a strict terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictTerminalFullSliceChoice/article.tex --lean tests/GapStrictTerminalFullSliceChoice/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictTerminalFullSliceChoice.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictTerminalFullSliceChoice "article.tex" "fnv1a64:c4a59b1d02c80190" with GapStrictTerminalFullSliceChoice.vocabulary
