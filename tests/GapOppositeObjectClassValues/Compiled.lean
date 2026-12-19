import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An object marked by the opposite class.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeObjectClassValues/article.tex --lean tests/GapOppositeObjectClassValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeObjectClassValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeObjectClassValues "article.tex" "fnv1a64:7eb224c49d5251e7" with GapOppositeObjectClassValues.vocabulary
