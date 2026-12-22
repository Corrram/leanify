import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the Yoneda representable evaluation component.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableYonedaComponentRecoveries/article.tex --lean tests/GapRepresentableYonedaComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableYonedaComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableYonedaComponentRecoveries "article.tex" "fnv1a64:1df0dbe2004968ee" with GapRepresentableYonedaComponentRecoveries.vocabulary
