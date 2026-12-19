import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure arrow associated to a product coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryCoalgebraEquivalenceMaps/article.tex --lean tests/GapBinaryCoalgebraEquivalenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryCoalgebraEquivalenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryCoalgebraEquivalenceMaps "article.tex" "fnv1a64:7ba49081668ca357" with GapBinaryCoalgebraEquivalenceMaps.vocabulary
