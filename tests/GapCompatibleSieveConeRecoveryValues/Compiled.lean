import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The compatible family of the associated cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleSieveConeRecoveryValues/article.tex --lean tests/GapCompatibleSieveConeRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleSieveConeRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleSieveConeRecoveryValues "article.tex" "fnv1a64:16dab33dd708889d" with GapCompatibleSieveConeRecoveryValues.vocabulary
