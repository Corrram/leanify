import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of an internal action.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalActionPairs/article.tex --lean tests/GapInternalActionPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalActionPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalActionPairs "article.tex" "fnv1a64:818b218457db58ae" with GapInternalActionPairs.vocabulary
