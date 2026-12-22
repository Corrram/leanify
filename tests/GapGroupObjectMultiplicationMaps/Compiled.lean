import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing a group object morphism from the unit and multiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupObjectMultiplicationMaps/article.tex --lean tests/GapGroupObjectMultiplicationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupObjectMultiplicationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupObjectMultiplicationMaps "article.tex" "fnv1a64:eaf7c1590bcffb2b" with GapGroupObjectMultiplicationMaps.vocabulary
