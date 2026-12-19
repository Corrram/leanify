import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the unit constraint of a lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxPseudoUnitComparisons/article.tex --lean tests/GapLaxPseudoUnitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxPseudoUnitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxPseudoUnitComparisons "article.tex" "fnv1a64:798abe9d432b0cb8" with GapLaxPseudoUnitComparisons.vocabulary
