import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unfolding a coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientCoalgebraData/article.tex --lean tests/GapQuotientCoalgebraData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientCoalgebraData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientCoalgebraData "article.tex" "fnv1a64:71789a1a4fe0d315" with GapQuotientCoalgebraData.vocabulary
