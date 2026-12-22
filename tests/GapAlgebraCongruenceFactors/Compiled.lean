import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a coarser algebra congruence.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCongruenceFactors/article.tex --lean tests/GapAlgebraCongruenceFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCongruenceFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCongruenceFactors "article.tex" "fnv1a64:69ce63181e2a4919" with GapAlgebraCongruenceFactors.vocabulary
