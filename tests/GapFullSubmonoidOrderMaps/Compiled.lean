import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The full submonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullSubmonoidOrderMaps/article.tex --lean tests/GapFullSubmonoidOrderMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullSubmonoidOrderMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullSubmonoidOrderMaps "article.tex" "fnv1a64:977fcd8a3861e9a0" with GapFullSubmonoidOrderMaps.vocabulary
