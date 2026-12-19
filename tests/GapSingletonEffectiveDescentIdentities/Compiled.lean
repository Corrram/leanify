import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the singleton effective epimorphism along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonEffectiveDescentIdentities/article.tex --lean tests/GapSingletonEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonEffectiveDescentIdentities "article.tex" "fnv1a64:190274785ecb2c98" with GapSingletonEffectiveDescentIdentities.vocabulary
