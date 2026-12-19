import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of iterated limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedLimitComponents/article.tex --lean tests/GapIteratedLimitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedLimitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedLimitComponents "article.tex" "fnv1a64:70831f5673cd6114" with GapIteratedLimitComponents.vocabulary
