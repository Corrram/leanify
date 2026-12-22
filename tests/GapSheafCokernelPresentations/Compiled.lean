import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presenting the cokernel of a map of free sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafCokernelPresentations/article.tex --lean tests/GapSheafCokernelPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafCokernelPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafCokernelPresentations "article.tex" "fnv1a64:43d2f2bef7de7f92" with GapSheafCokernelPresentations.vocabulary
