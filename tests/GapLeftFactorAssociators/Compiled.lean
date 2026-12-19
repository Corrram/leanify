import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reassociating three objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFactorAssociators/article.tex --lean tests/GapLeftFactorAssociators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFactorAssociators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFactorAssociators "article.tex" "fnv1a64:7b03cb2a27040b29" with GapLeftFactorAssociators.vocabulary
