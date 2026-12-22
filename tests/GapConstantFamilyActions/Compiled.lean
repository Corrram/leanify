import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Powers and copowers of a morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantFamilyActions/article.tex --lean tests/GapConstantFamilyActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantFamilyActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantFamilyActions "article.tex" "fnv1a64:f65fecd741626883" with GapConstantFamilyActions.vocabulary
