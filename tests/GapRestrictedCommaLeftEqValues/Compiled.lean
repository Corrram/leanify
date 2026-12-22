import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of a restricted comma equality comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaLeftEqValues/article.tex --lean tests/GapRestrictedCommaLeftEqValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaLeftEqValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaLeftEqValues "article.tex" "fnv1a64:959e500658a0a8ad" with GapRestrictedCommaLeftEqValues.vocabulary
