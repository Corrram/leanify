import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iterated slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedMonoSlices/article.tex --lean tests/GapIteratedMonoSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedMonoSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedMonoSlices "article.tex" "fnv1a64:3ea6a5b09ef1c1b8" with GapIteratedMonoSlices.vocabulary
