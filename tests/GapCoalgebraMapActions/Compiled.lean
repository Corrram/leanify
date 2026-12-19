import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating coalgebra homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraMapActions/article.tex --lean tests/GapCoalgebraMapActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraMapActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraMapActions "article.tex" "fnv1a64:b51473bf4489354b" with GapCoalgebraMapActions.vocabulary
