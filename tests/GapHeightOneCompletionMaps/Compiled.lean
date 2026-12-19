import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Completions of the rationals at height one primes.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeightOneCompletionMaps/article.tex --lean tests/GapHeightOneCompletionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeightOneCompletionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeightOneCompletionMaps "article.tex" "fnv1a64:6bc737a5b3e5eebf" with GapHeightOneCompletionMaps.vocabulary
