import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A strictly increasing rank is increasing on ancestral pairs of equal dimension.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairingRankRestriction/article.tex --lean tests/GapPairingRankRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairingRankRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairingRankRestriction "article.tex" "fnv1a64:ef3520f92b78174f" with GapPairingRankRestriction.vocabulary
