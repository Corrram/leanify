import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for descent pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentIdentityComparisons/article.tex --lean tests/GapDescentIdentityComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentIdentityComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentIdentityComparisons "article.tex" "fnv1a64:3560a9b13104ba99" with GapDescentIdentityComparisons.vocabulary
