import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators under maps of power bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapPowerBasisGeneratorMaps/article.tex --lean tests/GapPowerBasisGeneratorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPowerBasisGeneratorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPowerBasisGeneratorMaps "article.tex" "fnv1a64:ebf4f9d732940101" with GapPowerBasisGeneratorMaps.vocabulary
