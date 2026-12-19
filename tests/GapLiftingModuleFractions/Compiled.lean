import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating module fractions under a lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftingModuleFractions/article.tex --lean tests/GapLiftingModuleFractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftingModuleFractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftingModuleFractions "article.tex" "fnv1a64:e089292f25713423" with GapLiftingModuleFractions.vocabulary
