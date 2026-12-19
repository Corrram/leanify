import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels of preradicals.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreradicalObjectForks/article.tex --lean tests/GapPreradicalObjectForks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreradicalObjectForks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreradicalObjectForks "article.tex" "fnv1a64:b81c698b02b1f95b" with GapPreradicalObjectForks.vocabulary
