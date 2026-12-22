import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characteristic maps of presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafCharacteristicMaps/article.tex --lean tests/GapPresheafCharacteristicMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafCharacteristicMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafCharacteristicMaps "article.tex" "fnv1a64:198c5988e55920d3" with GapPresheafCharacteristicMaps.vocabulary
