import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong recursion and initial windows.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongRecursionEquations/article.tex --lean tests/GapStrongRecursionEquations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongRecursionEquations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongRecursionEquations "article.tex" "fnv1a64:72ffed430fa20972" with GapStrongRecursionEquations.vocabulary
