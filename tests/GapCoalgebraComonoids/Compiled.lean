import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coalgebras and comonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraComonoids/article.tex --lean tests/GapCoalgebraComonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraComonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraComonoids "article.tex" "fnv1a64:5eedc14185360bdb" with GapCoalgebraComonoids.vocabulary
