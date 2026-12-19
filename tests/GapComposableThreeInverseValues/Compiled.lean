import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Last component of an inverse diagram isomorphism of length three.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposableThreeInverseValues/article.tex --lean tests/GapComposableThreeInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposableThreeInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposableThreeInverseValues "article.tex" "fnv1a64:9dd36507eaa3bd8f" with GapComposableThreeInverseValues.vocabulary
