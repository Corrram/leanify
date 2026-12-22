import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms in walking diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkingArrows/article.tex --lean tests/GapWalkingArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkingArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkingArrows "article.tex" "fnv1a64:36078dfa760a8c0b" with GapWalkingArrows.vocabulary
