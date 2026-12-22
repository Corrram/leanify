import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comultiplications and antipodes.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraChoices/article.tex --lean tests/GapCoalgebraChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraChoices "article.tex" "fnv1a64:ca3e4d5fd886ab40" with GapCoalgebraChoices.vocabulary
