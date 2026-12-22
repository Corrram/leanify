import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the Yoneda curried evaluation component.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedYonedaComponentRecoveries/article.tex --lean tests/GapCurriedYonedaComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedYonedaComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedYonedaComponentRecoveries "article.tex" "fnv1a64:89c42301c9c8fe00" with GapCurriedYonedaComponentRecoveries.vocabulary
