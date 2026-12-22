import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A rank on simplicial pairs increases along the ancestral relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairingCoreRank/article.tex --lean tests/GapPairingCoreRank/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairingCoreRank.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairingCoreRank "article.tex" "fnv1a64:d30ee49d509f93ee" with GapPairingCoreRank.vocabulary
