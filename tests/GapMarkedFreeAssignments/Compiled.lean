import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a generator assignment.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedFreeAssignments/article.tex --lean tests/GapMarkedFreeAssignments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedFreeAssignments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedFreeAssignments "article.tex" "fnv1a64:8ccdb53597e9b119" with GapMarkedFreeAssignments.vocabulary
