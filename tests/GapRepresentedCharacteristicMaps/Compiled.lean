import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The characteristic map of a represented subobject.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentedCharacteristicMaps/article.tex --lean tests/GapRepresentedCharacteristicMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentedCharacteristicMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentedCharacteristicMaps "article.tex" "fnv1a64:ff04166b32bef726" with GapRepresentedCharacteristicMaps.vocabulary
