import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations in a monoid coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidCoproductRelations/article.tex --lean tests/GapMonoidCoproductRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidCoproductRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidCoproductRelations "article.tex" "fnv1a64:28c6ce88a6f901ff" with GapMonoidCoproductRelations.vocabulary
