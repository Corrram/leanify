import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cardinal bounds on supports.
Regenerate the pin with

    lake exe leanify prepare tests/GapHahnSupportBounds/article.tex --lean tests/GapHahnSupportBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHahnSupportBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHahnSupportBounds "article.tex" "fnv1a64:31e27e7ca979800c" with GapHahnSupportBounds.vocabulary
