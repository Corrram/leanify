import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Turning a monoid action into a functor and back.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneObjectActionEvaluation/article.tex --lean tests/GapOneObjectActionEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneObjectActionEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneObjectActionEvaluation "article.tex" "fnv1a64:43d694cafb9d741a" with GapOneObjectActionEvaluation.vocabulary
