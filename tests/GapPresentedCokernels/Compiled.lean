import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of cokernels.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedCokernels/article.tex --lean tests/GapPresentedCokernels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedCokernels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedCokernels "article.tex" "fnv1a64:8584babd1386b61c" with GapPresentedCokernels.vocabulary
