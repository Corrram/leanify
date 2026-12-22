import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a pointwise right Kan extension along an object isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightPointwiseObjectIsoValues/article.tex --lean tests/GapRightPointwiseObjectIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightPointwiseObjectIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightPointwiseObjectIsoValues "article.tex" "fnv1a64:8ae011aac75b7d79" with GapRightPointwiseObjectIsoValues.vocabulary
