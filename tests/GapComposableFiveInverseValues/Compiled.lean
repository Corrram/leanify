import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Last component of an inverse diagram isomorphism of length five.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposableFiveInverseValues/article.tex --lean tests/GapComposableFiveInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposableFiveInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposableFiveInverseValues "article.tex" "fnv1a64:6c6e65d854f5ea39" with GapComposableFiveInverseValues.vocabulary
