import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an algebra from a coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorMateRecovery/article.tex --lean tests/GapEndofunctorMateRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorMateRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorMateRecovery "article.tex" "fnv1a64:87ca89b060165a35" with GapEndofunctorMateRecovery.vocabulary
