import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of ladders between chains.
Regenerate the pin with

    lake exe leanify prepare tests/GapLadderComponents/article.tex --lean tests/GapLadderComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLadderComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLadderComponents "article.tex" "fnv1a64:b4673e8373c9165b" with GapLadderComponents.vocabulary
