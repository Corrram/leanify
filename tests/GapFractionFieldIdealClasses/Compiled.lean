import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fractional ideals in a field of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionFieldIdealClasses/article.tex --lean tests/GapFractionFieldIdealClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionFieldIdealClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionFieldIdealClasses "article.tex" "fnv1a64:f76ce2ed2adf6576" with GapFractionFieldIdealClasses.vocabulary
