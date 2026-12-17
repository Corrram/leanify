import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First factors of monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorialFactors/article.tex --lean tests/GapFunctorialFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorialFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorialFactors "article.tex" "fnv1a64:350bfb9508211b12" with GapFunctorialFactors.vocabulary
