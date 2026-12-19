import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit comparisons for forgetful functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraForgetfulUnits/article.tex --lean tests/GapCoalgebraForgetfulUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraForgetfulUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraForgetfulUnits "article.tex" "fnv1a64:cae54e21bd4ca38f" with GapCoalgebraForgetfulUnits.vocabulary
