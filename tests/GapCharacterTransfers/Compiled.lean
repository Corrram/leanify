import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transfer of subgroup characters.
Regenerate the pin with

    lake exe leanify prepare tests/GapCharacterTransfers/article.tex --lean tests/GapCharacterTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCharacterTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCharacterTransfers "article.tex" "fnv1a64:e3b540ffa7b95be2" with GapCharacterTransfers.vocabulary
