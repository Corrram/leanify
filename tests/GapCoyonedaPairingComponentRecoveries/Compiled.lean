import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the Coyoneda pairing component.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaPairingComponentRecoveries/article.tex --lean tests/GapCoyonedaPairingComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaPairingComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaPairingComponentRecoveries "article.tex" "fnv1a64:2a787663fd884c1e" with GapCoyonedaPairingComponentRecoveries.vocabulary
