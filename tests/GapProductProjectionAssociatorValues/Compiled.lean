import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a reassociated functor into a product.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductProjectionAssociatorValues/article.tex --lean tests/GapProductProjectionAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductProjectionAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductProjectionAssociatorValues "article.tex" "fnv1a64:4a8a9bd80dea3090" with GapProductProjectionAssociatorValues.vocabulary
