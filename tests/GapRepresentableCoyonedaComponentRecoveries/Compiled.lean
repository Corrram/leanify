import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the Coyoneda representable evaluation component.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableCoyonedaComponentRecoveries/article.tex --lean tests/GapRepresentableCoyonedaComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableCoyonedaComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableCoyonedaComponentRecoveries "article.tex" "fnv1a64:25b487ef518fe524" with GapRepresentableCoyonedaComponentRecoveries.vocabulary
