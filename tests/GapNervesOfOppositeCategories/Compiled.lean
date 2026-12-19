import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The nerve of the double opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapNervesOfOppositeCategories/article.tex --lean tests/GapNervesOfOppositeCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNervesOfOppositeCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNervesOfOppositeCategories "article.tex" "fnv1a64:e5b4f0b755d1aa5a" with GapNervesOfOppositeCategories.vocabulary
