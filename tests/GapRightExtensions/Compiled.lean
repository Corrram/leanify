import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of right Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensions/article.tex --lean tests/GapRightExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensions "article.tex" "fnv1a64:1edc3367e7b01c3e" with GapRightExtensions.vocabulary
