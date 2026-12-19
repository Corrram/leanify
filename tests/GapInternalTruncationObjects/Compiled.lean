import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects used in lower truncation.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalTruncationObjects/article.tex --lean tests/GapInternalTruncationObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalTruncationObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalTruncationObjects "article.tex" "fnv1a64:b6efeef80d087a21" with GapInternalTruncationObjects.vocabulary
