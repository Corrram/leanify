import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the pulled back shift adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackShiftAdjunctionUnitFormulas/article.tex --lean tests/GapPullbackShiftAdjunctionUnitFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackShiftAdjunctionUnitFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackShiftAdjunctionUnitFormulas "article.tex" "fnv1a64:ec33685fd55a0edc" with GapPullbackShiftAdjunctionUnitFormulas.vocabulary
