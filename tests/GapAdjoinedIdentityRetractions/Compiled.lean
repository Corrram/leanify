import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Retracting an adjoined identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedIdentityRetractions/article.tex --lean tests/GapAdjoinedIdentityRetractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedIdentityRetractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedIdentityRetractions "article.tex" "fnv1a64:0e86c2f25f82d540" with GapAdjoinedIdentityRetractions.vocabulary
