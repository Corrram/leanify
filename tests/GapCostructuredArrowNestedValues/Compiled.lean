import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstructing a nested costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowNestedValues/article.tex --lean tests/GapCostructuredArrowNestedValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowNestedValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowNestedValues "article.tex" "fnv1a64:0c4979a69c97a1e0" with GapCostructuredArrowNestedValues.vocabulary
