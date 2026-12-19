import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the degree one part of a refinement.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrehypercoverDegreeZeroValues/article.tex --lean tests/GapPrehypercoverDegreeZeroValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrehypercoverDegreeZeroValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrehypercoverDegreeZeroValues "article.tex" "fnv1a64:35bda9bb2427edca" with GapPrehypercoverDegreeZeroValues.vocabulary
