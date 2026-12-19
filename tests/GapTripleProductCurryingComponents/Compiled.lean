import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the ternary product currying comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapTripleProductCurryingComponents/article.tex --lean tests/GapTripleProductCurryingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTripleProductCurryingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTripleProductCurryingComponents "article.tex" "fnv1a64:78d9dbb2f0815404" with GapTripleProductCurryingComponents.vocabulary
