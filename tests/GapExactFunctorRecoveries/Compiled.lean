import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exact functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactFunctorRecoveries/article.tex --lean tests/GapExactFunctorRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactFunctorRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactFunctorRecoveries "article.tex" "fnv1a64:054d24df9030ec38" with GapExactFunctorRecoveries.vocabulary
