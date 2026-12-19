import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a successor extension to old indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSuccessorExtensionOldMaps/article.tex --lean tests/GapSuccessorExtensionOldMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSuccessorExtensionOldMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSuccessorExtensionOldMaps "article.tex" "fnv1a64:3ac3c0c8224bca56" with GapSuccessorExtensionOldMaps.vocabulary
