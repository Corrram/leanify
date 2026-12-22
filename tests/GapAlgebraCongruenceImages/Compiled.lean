import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebraic isomorphisms from quotient maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCongruenceImages/article.tex --lean tests/GapAlgebraCongruenceImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCongruenceImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCongruenceImages "article.tex" "fnv1a64:db97607cd565cfdd" with GapAlgebraCongruenceImages.vocabulary
