import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise composition of homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderArrowActions/article.tex --lean tests/GapOrderArrowActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderArrowActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderArrowActions "article.tex" "fnv1a64:920a580849ef6fba" with GapOrderArrowActions.vocabulary
