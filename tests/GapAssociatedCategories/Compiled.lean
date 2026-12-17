import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Categories associated to monoids and sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapAssociatedCategories/article.tex --lean tests/GapAssociatedCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAssociatedCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAssociatedCategories "article.tex" "fnv1a64:7625a93bed4e3a59" with GapAssociatedCategories.vocabulary
