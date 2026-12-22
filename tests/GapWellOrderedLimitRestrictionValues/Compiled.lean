import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a limit extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapWellOrderedLimitRestrictionValues/article.tex --lean tests/GapWellOrderedLimitRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWellOrderedLimitRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWellOrderedLimitRestrictionValues "article.tex" "fnv1a64:e2d08deae7285948" with GapWellOrderedLimitRestrictionValues.vocabulary
