import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components after dropping the first arrow of a chain.
Regenerate the pin with

    lake exe leanify prepare tests/GapChainTailTransformationValues/article.tex --lean tests/GapChainTailTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChainTailTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChainTailTransformationValues "article.tex" "fnv1a64:0039783fcb5304c6" with GapChainTailTransformationValues.vocabulary
