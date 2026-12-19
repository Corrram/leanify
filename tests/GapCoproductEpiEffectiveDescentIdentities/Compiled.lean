import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the effective coproduct descent family along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoproductEpiEffectiveDescentIdentities/article.tex --lean tests/GapCoproductEpiEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoproductEpiEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoproductEpiEffectiveDescentIdentities "article.tex" "fnv1a64:476ae0b539df9b97" with GapCoproductEpiEffectiveDescentIdentities.vocabulary
