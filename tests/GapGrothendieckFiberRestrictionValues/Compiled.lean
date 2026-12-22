import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for restriction to a Grothendieck fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckFiberRestrictionValues/article.tex --lean tests/GapGrothendieckFiberRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckFiberRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckFiberRestrictionValues "article.tex" "fnv1a64:d188d4df9d6b7e78" with GapGrothendieckFiberRestrictionValues.vocabulary
