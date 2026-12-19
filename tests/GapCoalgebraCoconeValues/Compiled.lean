import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of the induced cocone for a diagram of coalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraCoconeValues/article.tex --lean tests/GapCoalgebraCoconeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraCoconeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraCoconeValues "article.tex" "fnv1a64:01e2174015becaa2" with GapCoalgebraCoconeValues.vocabulary
