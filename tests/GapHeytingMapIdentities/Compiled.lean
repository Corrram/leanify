import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity composition and rebundling.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeytingMapIdentities/article.tex --lean tests/GapHeytingMapIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeytingMapIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeytingMapIdentities "article.tex" "fnv1a64:577bdf8f63ff02f1" with GapHeytingMapIdentities.vocabulary
