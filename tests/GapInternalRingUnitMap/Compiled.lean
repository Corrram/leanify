import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preservation of the unit by a morphism of internal rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalRingUnitMap/article.tex --lean tests/GapInternalRingUnitMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalRingUnitMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalRingUnitMap "article.tex" "fnv1a64:653751372c085143" with GapInternalRingUnitMap.vocabulary
