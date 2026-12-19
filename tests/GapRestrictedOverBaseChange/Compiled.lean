import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the base of a restricted slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedOverBaseChange/article.tex --lean tests/GapRestrictedOverBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedOverBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedOverBaseChange "article.tex" "fnv1a64:46bfc318e4490c2e" with GapRestrictedOverBaseChange.vocabulary
