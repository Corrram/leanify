import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a presheaf element through the restricted Yoneda counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedYonedaCounitRecovery/article.tex --lean tests/GapRestrictedYonedaCounitRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedYonedaCounitRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedYonedaCounitRecovery "article.tex" "fnv1a64:b315538b2402242b" with GapRestrictedYonedaCounitRecovery.vocabulary
