import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): transfinite iteration diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteIterationDiagrams/article.tex --lean tests/GapTransfiniteIterationDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteIterationDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteIterationDiagrams "article.tex" "fnv1a64:5ee4cc4bf6190edd" with GapTransfiniteIterationDiagrams.vocabulary
