import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the isomorphism extended effective family along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapPostIsoEffectiveDescentIdentities/article.tex --lean tests/GapPostIsoEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPostIsoEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPostIsoEffectiveDescentIdentities "article.tex" "fnv1a64:fb26e2547c794453" with GapPostIsoEffectiveDescentIdentities.vocabulary
