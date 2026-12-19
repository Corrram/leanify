import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First homology cycles and cohomology with trivial action.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialCoefficientGroups/article.tex --lean tests/GapTrivialCoefficientGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialCoefficientGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialCoefficientGroups "article.tex" "fnv1a64:839467bc229f6afc" with GapTrivialCoefficientGroups.vocabulary
