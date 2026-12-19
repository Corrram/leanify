import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The middle variable of the associator in the category of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryMiddleAssociatorValues/article.tex --lean tests/GapBicategoryMiddleAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryMiddleAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryMiddleAssociatorValues "article.tex" "fnv1a64:0c258a39b23ab13a" with GapBicategoryMiddleAssociatorValues.vocabulary
