import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the pushout comparison along equal maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderBaseChangeEqualityValues/article.tex --lean tests/GapUnderBaseChangeEqualityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderBaseChangeEqualityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderBaseChangeEqualityValues "article.tex" "fnv1a64:bc6a5619407e2ca4" with GapUnderBaseChangeEqualityValues.vocabulary
