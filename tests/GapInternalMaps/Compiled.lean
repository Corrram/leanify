import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additive actions and counits.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalMaps/article.tex --lean tests/GapInternalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalMaps "article.tex" "fnv1a64:55e2b097cd8bca33" with GapInternalMaps.vocabulary
