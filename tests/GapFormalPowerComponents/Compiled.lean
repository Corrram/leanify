import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of formal power projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalPowerComponents/article.tex --lean tests/GapFormalPowerComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalPowerComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalPowerComponents "article.tex" "fnv1a64:e9013f8cebe578b9" with GapFormalPowerComponents.vocabulary
