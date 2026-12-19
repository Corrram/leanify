import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representable maps and effective presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedPresentationMaps/article.tex --lean tests/GapCondensedPresentationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedPresentationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedPresentationMaps "article.tex" "fnv1a64:e2ffb7b03ae549d6" with GapCondensedPresentationMaps.vocabulary
