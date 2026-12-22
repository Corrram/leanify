import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map equalizes the cofree pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraEqualizerLegs/article.tex --lean tests/GapCoalgebraEqualizerLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraEqualizerLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraEqualizerLegs "article.tex" "fnv1a64:e4b2931ee0d6af3c" with GapCoalgebraEqualizerLegs.vocabulary
