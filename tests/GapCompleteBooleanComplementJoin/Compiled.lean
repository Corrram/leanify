import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An element and its complement join to the greatest element in a complete Boolean algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteBooleanComplementJoin/article.tex --lean tests/GapCompleteBooleanComplementJoin/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteBooleanComplementJoin.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteBooleanComplementJoin "article.tex" "fnv1a64:242e0664934e824f" with GapCompleteBooleanComplementJoin.vocabulary
