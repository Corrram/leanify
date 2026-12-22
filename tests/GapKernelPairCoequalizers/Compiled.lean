import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernel pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelPairCoequalizers/article.tex --lean tests/GapKernelPairCoequalizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelPairCoequalizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelPairCoequalizers "article.tex" "fnv1a64:49e7dc0b15c2af12" with GapKernelPairCoequalizers.vocabulary
