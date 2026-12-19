import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the costructured arrow projection comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowProjectionIdentityValues/article.tex --lean tests/GapCostructuredArrowProjectionIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowProjectionIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowProjectionIdentityValues "article.tex" "fnv1a64:fc42e7d2d57a59c7" with GapCostructuredArrowProjectionIdentityValues.vocabulary
