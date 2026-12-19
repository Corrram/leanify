import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheafification units under continuous pushforward.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousPushforwardSheafificationUnits/article.tex --lean tests/GapContinuousPushforwardSheafificationUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousPushforwardSheafificationUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousPushforwardSheafificationUnits "article.tex" "fnv1a64:301b259646722b2c" with GapContinuousPushforwardSheafificationUnits.vocabulary
