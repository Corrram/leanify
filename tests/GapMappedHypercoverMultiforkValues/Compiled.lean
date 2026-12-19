import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits of mapped hypercover multiforks.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedHypercoverMultiforkValues/article.tex --lean tests/GapMappedHypercoverMultiforkValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedHypercoverMultiforkValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedHypercoverMultiforkValues "article.tex" "fnv1a64:deb41b8e3579b60f" with GapMappedHypercoverMultiforkValues.vocabulary
