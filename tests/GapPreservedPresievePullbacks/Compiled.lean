import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks of arrows of a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservedPresievePullbacks/article.tex --lean tests/GapPreservedPresievePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservedPresievePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservedPresievePullbacks "article.tex" "fnv1a64:6394dbf6a09afb0e" with GapPreservedPresievePullbacks.vocabulary
