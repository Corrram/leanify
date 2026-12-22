import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characters on direct sums and double duals.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveCharacterSums/article.tex --lean tests/GapAdditiveCharacterSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveCharacterSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveCharacterSums "article.tex" "fnv1a64:c0c645175e7a9a12" with GapAdditiveCharacterSums.vocabulary
