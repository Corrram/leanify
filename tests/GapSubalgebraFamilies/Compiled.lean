import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subalgebra families.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubalgebraFamilies/article.tex --lean tests/GapSubalgebraFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubalgebraFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubalgebraFamilies "article.tex" "fnv1a64:36012b591bb90c40" with GapSubalgebraFamilies.vocabulary
