import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left inverse law in an internal additive group.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalAddGroupInverse/article.tex --lean tests/GapInternalAddGroupInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalAddGroupInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalAddGroupInverse "article.tex" "fnv1a64:6911c9d7fd6f5a28" with GapInternalAddGroupInverse.vocabulary
