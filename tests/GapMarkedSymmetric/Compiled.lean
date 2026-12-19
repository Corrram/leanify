import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Insertion and deletion in symmetric powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedSymmetric/article.tex --lean tests/GapMarkedSymmetric/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedSymmetric.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedSymmetric "article.tex" "fnv1a64:d87c15d2a3523323" with GapMarkedSymmetric.vocabulary
