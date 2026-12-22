import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images under exact functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactFunctorImages/article.tex --lean tests/GapExactFunctorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactFunctorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactFunctorImages "article.tex" "fnv1a64:e1c11eaa9303e6b0" with GapExactFunctorImages.vocabulary
