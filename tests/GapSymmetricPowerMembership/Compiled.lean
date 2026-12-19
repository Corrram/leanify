import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership and multiplicities in symmetric powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricPowerMembership/article.tex --lean tests/GapSymmetricPowerMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricPowerMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricPowerMembership "article.tex" "fnv1a64:40d105dda097455a" with GapSymmetricPowerMembership.vocabulary
