import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of pullbacks along equal site arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapEqualSlicePullbacks/article.tex --lean tests/GapEqualSlicePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEqualSlicePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEqualSlicePullbacks "article.tex" "fnv1a64:375abfde942ac45b" with GapEqualSlicePullbacks.vocabulary
