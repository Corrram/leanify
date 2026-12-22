import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying arrows in a restricted slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCostructuredSlices/article.tex --lean tests/GapRestrictedCostructuredSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCostructuredSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCostructuredSlices "article.tex" "fnv1a64:49f354b1764baad4" with GapRestrictedCostructuredSlices.vocabulary
