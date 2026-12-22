import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the coproduct isomorphism family along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoproductIsoEffectiveDescentIdentities/article.tex --lean tests/GapCoproductIsoEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoproductIsoEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoproductIsoEffectiveDescentIdentities "article.tex" "fnv1a64:4cb79e1fb23d8f9a" with GapCoproductIsoEffectiveDescentIdentities.vocabulary
