import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting structure from invertible self-maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvertibleSelfMapData/article.tex --lean tests/GapInvertibleSelfMapData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvertibleSelfMapData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvertibleSelfMapData "article.tex" "fnv1a64:3369825100665241" with GapInvertibleSelfMapData.vocabulary
