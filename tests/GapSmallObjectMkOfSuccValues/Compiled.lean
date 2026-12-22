import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The successor step of a transfinite iteration.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallObjectMkOfSuccValues/article.tex --lean tests/GapSmallObjectMkOfSuccValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallObjectMkOfSuccValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallObjectMkOfSuccValues "article.tex" "fnv1a64:7e5813ce225825bd" with GapSmallObjectMkOfSuccValues.vocabulary
