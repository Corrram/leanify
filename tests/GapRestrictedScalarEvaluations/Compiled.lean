import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Acting through a restriction of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedScalarEvaluations/article.tex --lean tests/GapRestrictedScalarEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedScalarEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedScalarEvaluations "article.tex" "fnv1a64:d2bc17a38e442491" with GapRestrictedScalarEvaluations.vocabulary
