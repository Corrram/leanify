import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of coalgebra equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraEquivalenceLaws/article.tex --lean tests/GapCoalgebraEquivalenceLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraEquivalenceLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraEquivalenceLaws "article.tex" "fnv1a64:90579e08721aa671" with GapCoalgebraEquivalenceLaws.vocabulary
