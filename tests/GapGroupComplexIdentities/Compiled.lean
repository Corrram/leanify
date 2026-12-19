import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity morphisms of group complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupComplexIdentities/article.tex --lean tests/GapGroupComplexIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupComplexIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupComplexIdentities "article.tex" "fnv1a64:dab434961489acba" with GapGroupComplexIdentities.vocabulary
