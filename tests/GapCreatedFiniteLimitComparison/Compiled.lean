import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a created finite limit is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapCreatedFiniteLimitComparison/article.tex --lean tests/GapCreatedFiniteLimitComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCreatedFiniteLimitComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCreatedFiniteLimitComparison "article.tex" "fnv1a64:084d64a6822a019d" with GapCreatedFiniteLimitComparison.vocabulary
