import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elements of magma and semiring objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMagmaSemiringElements/article.tex --lean tests/GapMagmaSemiringElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMagmaSemiringElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMagmaSemiringElements "article.tex" "fnv1a64:59095b7a45e5f5b8" with GapMagmaSemiringElements.vocabulary
