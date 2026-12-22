import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The diagonal of the equivalence relation of a kernel pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelPairRelationValues/article.tex --lean tests/GapKernelPairRelationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelPairRelationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelPairRelationValues "article.tex" "fnv1a64:a6495dd52a066787" with GapKernelPairRelationValues.vocabulary
