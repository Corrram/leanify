import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the section corresponding to a limit point.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetLimitSectionComponents/article.tex --lean tests/GapSetLimitSectionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetLimitSectionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetLimitSectionComponents "article.tex" "fnv1a64:2a7832db003df21e" with GapSetLimitSectionComponents.vocabulary
