import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The attaching map of a generating cell forms a commutative square.
Regenerate the pin with

    lake exe leanify prepare tests/GapCellAttachmentSquare/article.tex --lean tests/GapCellAttachmentSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCellAttachmentSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCellAttachmentSquare "article.tex" "fnv1a64:1b3693f64e49e259" with GapCellAttachmentSquare.vocabulary
