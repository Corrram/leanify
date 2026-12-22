import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the inverse adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualEquivalenceAdjunctionValues/article.tex --lean tests/GapDualEquivalenceAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualEquivalenceAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualEquivalenceAdjunctionValues "article.tex" "fnv1a64:dc5dba2b567b16d0" with GapDualEquivalenceAdjunctionValues.vocabulary
