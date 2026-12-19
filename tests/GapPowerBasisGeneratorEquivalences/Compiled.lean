import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of power basis generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapPowerBasisGeneratorEquivalences/article.tex --lean tests/GapPowerBasisGeneratorEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPowerBasisGeneratorEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPowerBasisGeneratorEquivalences "article.tex" "fnv1a64:ed868ece70830621" with GapPowerBasisGeneratorEquivalences.vocabulary
