import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations from one type to another, permutations as bijective maps, equicontinuous families of maps and their uniform sums and products.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelFam2/article.tex --lean tests/GapRelFam2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelFam2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelFam2 "article.tex" "fnv1a64:05d60bb82c73d302" with GapRelFam2.vocabulary
