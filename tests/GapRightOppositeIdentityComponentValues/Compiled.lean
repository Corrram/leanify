import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right opposite of an identity functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightOppositeIdentityComponentValues/article.tex --lean tests/GapRightOppositeIdentityComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightOppositeIdentityComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightOppositeIdentityComponentValues "article.tex" "fnv1a64:985970eeef8d93db" with GapRightOppositeIdentityComponentValues.vocabulary
