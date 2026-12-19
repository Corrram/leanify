import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The splitting attached to a cofibrant Brown factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofibrantBrownSplitting/article.tex --lean tests/GapCofibrantBrownSplitting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofibrantBrownSplitting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofibrantBrownSplitting "article.tex" "fnv1a64:fc9b2a0c5ece4cd9" with GapCofibrantBrownSplitting.vocabulary
