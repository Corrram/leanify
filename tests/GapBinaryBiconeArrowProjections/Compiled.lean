import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection of a morphism of binary bicones.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBiconeArrowProjections/article.tex --lean tests/GapBinaryBiconeArrowProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBiconeArrowProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBiconeArrowProjections "article.tex" "fnv1a64:9893abca4c6fc646" with GapBinaryBiconeArrowProjections.vocabulary
