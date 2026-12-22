import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equivalence of iterated slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedSlices/article.tex --lean tests/GapIteratedSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedSlices "article.tex" "fnv1a64:1501bfa893596bc2" with GapIteratedSlices.vocabulary
