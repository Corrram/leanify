import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying isomorphism of restricted costructured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCostructuredArrowIsoValues/article.tex --lean tests/GapRestrictedCostructuredArrowIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCostructuredArrowIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCostructuredArrowIsoValues "article.tex" "fnv1a64:a975c7f5875e9441" with GapRestrictedCostructuredArrowIsoValues.vocabulary
