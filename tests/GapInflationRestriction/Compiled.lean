import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inflation and restriction.
Regenerate the pin with

    lake exe leanify prepare tests/GapInflationRestriction/article.tex --lean tests/GapInflationRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInflationRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInflationRestriction "article.tex" "fnv1a64:671101710382f235" with GapInflationRestriction.vocabulary
