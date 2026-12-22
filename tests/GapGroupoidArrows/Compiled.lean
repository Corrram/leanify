import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Groupoids and bicategorical identities.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupoidArrows/article.tex --lean tests/GapGroupoidArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupoidArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupoidArrows "article.tex" "fnv1a64:82694ad794ac8393" with GapGroupoidArrows.vocabulary
