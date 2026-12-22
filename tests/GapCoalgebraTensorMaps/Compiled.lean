import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pure tensors under coalgebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraTensorMaps/article.tex --lean tests/GapCoalgebraTensorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraTensorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraTensorMaps "article.tex" "fnv1a64:d34ea874e03eb62c" with GapCoalgebraTensorMaps.vocabulary
