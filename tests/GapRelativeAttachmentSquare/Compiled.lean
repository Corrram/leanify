import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The attaching square at the stage of a specified relative cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeAttachmentSquare/article.tex --lean tests/GapRelativeAttachmentSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeAttachmentSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeAttachmentSquare "article.tex" "fnv1a64:0fef8c2afc56adb2" with GapRelativeAttachmentSquare.vocabulary
