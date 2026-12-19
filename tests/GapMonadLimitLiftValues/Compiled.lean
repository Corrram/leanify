import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying cone of a lifted algebra limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadLimitLiftValues/article.tex --lean tests/GapMonadLimitLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadLimitLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadLimitLiftValues "article.tex" "fnv1a64:a7728423c3b5b8ef" with GapMonadLimitLiftValues.vocabulary
