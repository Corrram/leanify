import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pushout square of the small cell attachment.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallCellAttachmentSquares/article.tex --lean tests/GapSmallCellAttachmentSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallCellAttachmentSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallCellAttachmentSquares "article.tex" "fnv1a64:7260421cc3ef5ec7" with GapSmallCellAttachmentSquares.vocabulary
