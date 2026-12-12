import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A module over an algebra and over its ring with compatible scalars (a scalar tower), and the tensor product of such a module with a module over the ring as a module over the algebra (batch TN, 2026-12-10): the actions, the maps that are linear over the algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorTN1/article.tex --lean tests/GapTensorTN1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorTN1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorTN1 "article.tex" "fnv1a64:1c280ee1efc021fa" with GapTensorTN1.vocabulary
