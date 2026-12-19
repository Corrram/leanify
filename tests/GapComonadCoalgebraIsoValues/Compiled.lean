import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a coalgebra isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadCoalgebraIsoValues/article.tex --lean tests/GapComonadCoalgebraIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadCoalgebraIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadCoalgebraIsoValues "article.tex" "fnv1a64:08ae9ac8934c06bf" with GapComonadCoalgebraIsoValues.vocabulary
