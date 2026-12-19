import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left variable of the associator in the category of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryLeftAssociatorValues/article.tex --lean tests/GapBicategoryLeftAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryLeftAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryLeftAssociatorValues "article.tex" "fnv1a64:f906cb74a008c69a" with GapBicategoryLeftAssociatorValues.vocabulary
