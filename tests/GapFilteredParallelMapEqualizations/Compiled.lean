import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen equalizing arrow in a filtered category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredParallelMapEqualizations/article.tex --lean tests/GapFilteredParallelMapEqualizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredParallelMapEqualizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredParallelMapEqualizations "article.tex" "fnv1a64:0e95568c7741ac76" with GapFilteredParallelMapEqualizations.vocabulary
