import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The shift comparison for return from the double opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnopUnopShiftComponents/article.tex --lean tests/GapUnopUnopShiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnopUnopShiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnopUnopShiftComponents "article.tex" "fnv1a64:7bce074e5162838e" with GapUnopUnopShiftComponents.vocabulary
