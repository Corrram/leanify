import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing the bimodule associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleAssociativityRecovery/article.tex --lean tests/GapBimoduleAssociativityRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleAssociativityRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleAssociativityRecovery "article.tex" "fnv1a64:36771faff7718990" with GapBimoduleAssociativityRecovery.vocabulary
