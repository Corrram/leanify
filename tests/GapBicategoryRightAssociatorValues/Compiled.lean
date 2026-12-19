import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right variable of the associator in the category of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryRightAssociatorValues/article.tex --lean tests/GapBicategoryRightAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryRightAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryRightAssociatorValues "article.tex" "fnv1a64:7f63fe838a33b1b3" with GapBicategoryRightAssociatorValues.vocabulary
