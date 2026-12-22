import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The carrier of a pointwise monoid object.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonFunctorCarrierValues/article.tex --lean tests/GapMonFunctorCarrierValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonFunctorCarrierValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonFunctorCarrierValues "article.tex" "fnv1a64:470c40cf3ebdf86a" with GapMonFunctorCarrierValues.vocabulary
