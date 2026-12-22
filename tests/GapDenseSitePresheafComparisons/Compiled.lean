import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension of an isomorphism along a cover dense functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSitePresheafComparisons/article.tex --lean tests/GapDenseSitePresheafComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSitePresheafComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSitePresheafComparisons "article.tex" "fnv1a64:647cd9c0d2560234" with GapDenseSitePresheafComparisons.vocabulary
