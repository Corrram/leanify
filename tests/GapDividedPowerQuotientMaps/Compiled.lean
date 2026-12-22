import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Divided powers of residue classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDividedPowerQuotientMaps/article.tex --lean tests/GapDividedPowerQuotientMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDividedPowerQuotientMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDividedPowerQuotientMaps "article.tex" "fnv1a64:3d464d3ca5a1af5e" with GapDividedPowerQuotientMaps.vocabulary
