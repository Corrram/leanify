import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left identity law for comonad coalgebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadCoalgebraIdentityComposites/article.tex --lean tests/GapComonadCoalgebraIdentityComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadCoalgebraIdentityComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadCoalgebraIdentityComposites "article.tex" "fnv1a64:f4522773b4297bc6" with GapComonadCoalgebraIdentityComposites.vocabulary
