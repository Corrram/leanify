import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing affine module sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineSheafComparisonMaps/article.tex --lean tests/GapAffineSheafComparisonMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineSheafComparisonMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineSheafComparisonMaps "article.tex" "fnv1a64:c03069ec2e0e1275" with GapAffineSheafComparisonMaps.vocabulary
