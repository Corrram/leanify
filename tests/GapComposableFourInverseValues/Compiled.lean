import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Last component of an inverse diagram isomorphism of length four.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposableFourInverseValues/article.tex --lean tests/GapComposableFourInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposableFourInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposableFourInverseValues "article.tex" "fnv1a64:9bff69bab14df9d5" with GapComposableFourInverseValues.vocabulary
