import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splittings of short complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenComplexSplittingMaps/article.tex --lean tests/GapChosenComplexSplittingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenComplexSplittingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenComplexSplittingMaps "article.tex" "fnv1a64:234138508aa5474b" with GapChosenComplexSplittingMaps.vocabulary
