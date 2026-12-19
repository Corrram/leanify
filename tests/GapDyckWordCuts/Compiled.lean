import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cutting a Dyck word at a return.
Regenerate the pin with

    lake exe leanify prepare tests/GapDyckWordCuts/article.tex --lean tests/GapDyckWordCuts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDyckWordCuts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDyckWordCuts "article.tex" "fnv1a64:4089174ff0bbe61d" with GapDyckWordCuts.vocabulary
