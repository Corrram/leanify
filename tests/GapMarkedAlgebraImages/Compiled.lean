import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images under algebra automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedAlgebraImages/article.tex --lean tests/GapMarkedAlgebraImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedAlgebraImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedAlgebraImages "article.tex" "fnv1a64:38db299b97c69270" with GapMarkedAlgebraImages.vocabulary
