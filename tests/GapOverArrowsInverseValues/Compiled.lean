import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the Yoneda arrow comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverArrowsInverseValues/article.tex --lean tests/GapOverArrowsInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverArrowsInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverArrowsInverseValues "article.tex" "fnv1a64:d12c1a6a79352c07" with GapOverArrowsInverseValues.vocabulary
