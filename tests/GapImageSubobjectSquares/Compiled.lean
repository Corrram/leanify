import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison between image subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageSubobjectSquares/article.tex --lean tests/GapImageSubobjectSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageSubobjectSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageSubobjectSquares "article.tex" "fnv1a64:2f18bddb670202a3" with GapImageSubobjectSquares.vocabulary
