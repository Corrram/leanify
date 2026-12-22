import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equalizing a small family in a cardinal filtered category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalFilteredParallelCocones/article.tex --lean tests/GapCardinalFilteredParallelCocones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalFilteredParallelCocones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalFilteredParallelCocones "article.tex" "fnv1a64:356a6d3232b7dc01" with GapCardinalFilteredParallelCocones.vocabulary
