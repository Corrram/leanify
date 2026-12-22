import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise composition of homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedArrowActions/article.tex --lean tests/GapBoundedArrowActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedArrowActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedArrowActions "article.tex" "fnv1a64:b00f8970558ee816" with GapBoundedArrowActions.vocabulary
