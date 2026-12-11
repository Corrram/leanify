import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations from one type to another, permutations as bijective maps, equicontinuous families of maps and their uniform sums and products.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelFam1/article.tex --lean tests/GapRelFam1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelFam1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelFam1 "article.tex" "fnv1a64:abe771fd43131d09" with GapRelFam1.vocabulary
