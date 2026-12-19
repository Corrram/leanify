import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of the saturated diagram of a covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverSaturatedSectionValues/article.tex --lean tests/GapPrecoverSaturatedSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverSaturatedSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverSaturatedSectionValues "article.tex" "fnv1a64:bacc73b52973bf34" with GapPrecoverSaturatedSectionValues.vocabulary
