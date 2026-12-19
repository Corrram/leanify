import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen equalizing arrow in a cofiltered category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofilteredParallelMapEqualizations/article.tex --lean tests/GapCofilteredParallelMapEqualizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofilteredParallelMapEqualizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofilteredParallelMapEqualizations "article.tex" "fnv1a64:61f5dbb620fd71c1" with GapCofilteredParallelMapEqualizations.vocabulary
