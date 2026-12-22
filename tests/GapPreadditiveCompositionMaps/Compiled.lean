import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additive composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreadditiveCompositionMaps/article.tex --lean tests/GapPreadditiveCompositionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreadditiveCompositionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreadditiveCompositionMaps "article.tex" "fnv1a64:e6b54adfe47f79f1" with GapPreadditiveCompositionMaps.vocabulary
