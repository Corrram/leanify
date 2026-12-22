import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A kernel colimit in a Grothendieck abelian category.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckKernelCoconeLegs/article.tex --lean tests/GapGrothendieckKernelCoconeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckKernelCoconeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckKernelCoconeLegs "article.tex" "fnv1a64:771f44157e39973b" with GapGrothendieckKernelCoconeLegs.vocabulary
