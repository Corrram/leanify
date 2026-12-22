import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The shift comparison for passage to the double opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpOpShiftComponents/article.tex --lean tests/GapOpOpShiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpOpShiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpOpShiftComponents "article.tex" "fnv1a64:8578b0d92184a9db" with GapOpOpShiftComponents.vocabulary
