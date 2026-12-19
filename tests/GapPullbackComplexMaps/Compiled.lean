import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks and their short complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackComplexMaps/article.tex --lean tests/GapPullbackComplexMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackComplexMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackComplexMaps "article.tex" "fnv1a64:7886ae53abb35003" with GapPullbackComplexMaps.vocabulary
