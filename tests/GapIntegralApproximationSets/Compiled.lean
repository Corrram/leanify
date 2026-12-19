import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite approximation in a number field.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralApproximationSets/article.tex --lean tests/GapIntegralApproximationSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralApproximationSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralApproximationSets "article.tex" "fnv1a64:c864de1fbbe12427" with GapIntegralApproximationSets.vocabulary
