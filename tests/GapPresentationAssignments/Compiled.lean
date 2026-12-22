import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assignments on group presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationAssignments/article.tex --lean tests/GapPresentationAssignments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationAssignments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationAssignments "article.tex" "fnv1a64:644930050bc3d801" with GapPresentationAssignments.vocabulary
