import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The symmetric relation of a pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutRelationSymmetry/article.tex --lean tests/GapPushoutRelationSymmetry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutRelationSymmetry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutRelationSymmetry "article.tex" "fnv1a64:7a7a921ef71a64a8" with GapPushoutRelationSymmetry.vocabulary
