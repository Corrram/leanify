import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action square of an internal additive module map.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddModActionSquare/article.tex --lean tests/GapAddModActionSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddModActionSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddModActionSquare "article.tex" "fnv1a64:591943a602603196" with GapAddModActionSquare.vocabulary
