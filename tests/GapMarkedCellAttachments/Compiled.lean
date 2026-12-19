import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The attaching maps in the small object construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedCellAttachments/article.tex --lean tests/GapMarkedCellAttachments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedCellAttachments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedCellAttachments "article.tex" "fnv1a64:f248e8858f8f262b" with GapMarkedCellAttachments.vocabulary
