import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates in a monic polynomial presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonicRootCoordinates/article.tex --lean tests/GapMonicRootCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonicRootCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonicRootCoordinates "article.tex" "fnv1a64:5ea05606db4fa357" with GapMonicRootCoordinates.vocabulary
