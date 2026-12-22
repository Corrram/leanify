import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the Yoneda reordered evaluation component.
Regenerate the pin with

    lake exe leanify prepare tests/GapReorderedYonedaComponentRecoveries/article.tex --lean tests/GapReorderedYonedaComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReorderedYonedaComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReorderedYonedaComponentRecoveries "article.tex" "fnv1a64:f753290cb0fa06c0" with GapReorderedYonedaComponentRecoveries.vocabulary
