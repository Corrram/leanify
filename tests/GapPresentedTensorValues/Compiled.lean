import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor product generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedTensorValues/article.tex --lean tests/GapPresentedTensorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedTensorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedTensorValues "article.tex" "fnv1a64:29bbc6064e1be686" with GapPresentedTensorValues.vocabulary
