import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Leg of a cocone over a bounded discrete family.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedFamilyCoconeValues/article.tex --lean tests/GapBoundedFamilyCoconeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedFamilyCoconeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedFamilyCoconeValues "article.tex" "fnv1a64:dbe08b0d6e810e0e" with GapBoundedFamilyCoconeValues.vocabulary
