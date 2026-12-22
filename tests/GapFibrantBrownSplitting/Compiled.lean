import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The splitting attached to a fibrant Brown factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFibrantBrownSplitting/article.tex --lean tests/GapFibrantBrownSplitting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFibrantBrownSplitting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFibrantBrownSplitting "article.tex" "fnv1a64:a9308257c3c41e35" with GapFibrantBrownSplitting.vocabulary
