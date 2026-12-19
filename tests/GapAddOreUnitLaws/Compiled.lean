import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units and powers in Ore localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddOreUnitLaws/article.tex --lean tests/GapAddOreUnitLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddOreUnitLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddOreUnitLaws "article.tex" "fnv1a64:daf88941ce5e29d1" with GapAddOreUnitLaws.vocabulary
