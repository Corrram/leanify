import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A cell attached at a given stage has that rank.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairingCellRank/article.tex --lean tests/GapPairingCellRank/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairingCellRank.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairingCellRank "article.tex" "fnv1a64:bca11864ee9bd22f" with GapPairingCellRank.vocabulary
