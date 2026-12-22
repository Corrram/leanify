import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between stages of a restricted diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedStageMaps/article.tex --lean tests/GapRestrictedStageMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedStageMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedStageMaps "article.tex" "fnv1a64:2e63566633da320f" with GapRestrictedStageMaps.vocabulary
