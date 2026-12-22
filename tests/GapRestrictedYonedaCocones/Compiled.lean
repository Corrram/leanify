import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocones over representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedYonedaCocones/article.tex --lean tests/GapRestrictedYonedaCocones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedYonedaCocones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedYonedaCocones "article.tex" "fnv1a64:234bb748f3c105ca" with GapRestrictedYonedaCocones.vocabulary
