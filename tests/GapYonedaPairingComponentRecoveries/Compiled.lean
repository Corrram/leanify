import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the Yoneda pairing component.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaPairingComponentRecoveries/article.tex --lean tests/GapYonedaPairingComponentRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaPairingComponentRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaPairingComponentRecoveries "article.tex" "fnv1a64:e6291cd24cc88780" with GapYonedaPairingComponentRecoveries.vocabulary
