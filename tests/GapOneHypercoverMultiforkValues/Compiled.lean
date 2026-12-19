import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a lift through a hypercover multifork.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneHypercoverMultiforkValues/article.tex --lean tests/GapOneHypercoverMultiforkValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneHypercoverMultiforkValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneHypercoverMultiforkValues "article.tex" "fnv1a64:91ea318c96f0b8ba" with GapOneHypercoverMultiforkValues.vocabulary
