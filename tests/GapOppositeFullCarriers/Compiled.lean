import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying objects in the opposite full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeFullCarriers/article.tex --lean tests/GapOppositeFullCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeFullCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeFullCarriers "article.tex" "fnv1a64:445140d57f5f125c" with GapOppositeFullCarriers.vocabulary
