import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Flattening a costructured arrow over precomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowPrecompositionValues/article.tex --lean tests/GapCostructuredArrowPrecompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowPrecompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowPrecompositionValues "article.tex" "fnv1a64:1ab7e24c037acc88" with GapCostructuredArrowPrecompositionValues.vocabulary
