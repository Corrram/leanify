import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a comma morphism given by the reversed square.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeCommaComponentValues/article.tex --lean tests/GapOppositeCommaComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeCommaComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeCommaComponentValues "article.tex" "fnv1a64:2939b5c9f57905eb" with GapOppositeCommaComponentValues.vocabulary
