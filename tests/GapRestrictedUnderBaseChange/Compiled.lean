import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the base of a restricted coslice.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedUnderBaseChange/article.tex --lean tests/GapRestrictedUnderBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedUnderBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedUnderBaseChange "article.tex" "fnv1a64:1a809028edc97dea" with GapRestrictedUnderBaseChange.vocabulary
