import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverses, wreath products and rational functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitProjections/article.tex --lean tests/GapUnitProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitProjections "article.tex" "fnv1a64:2c02a209271a49a8" with GapUnitProjections.vocabulary
