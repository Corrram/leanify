import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a local section at a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemePointEvaluation/article.tex --lean tests/GapSchemePointEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemePointEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemePointEvaluation "article.tex" "fnv1a64:38862aa179233778" with GapSchemePointEvaluation.vocabulary
