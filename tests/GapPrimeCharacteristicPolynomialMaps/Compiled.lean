import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Injective polynomial self maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimeCharacteristicPolynomialMaps/article.tex --lean tests/GapPrimeCharacteristicPolynomialMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimeCharacteristicPolynomialMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimeCharacteristicPolynomialMaps "article.tex" "fnv1a64:8576d26398ac3ec0" with GapPrimeCharacteristicPolynomialMaps.vocabulary
