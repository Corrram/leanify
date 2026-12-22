import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of a coalgebra morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraHomAssemblyValues/article.tex --lean tests/GapCoalgebraHomAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraHomAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraHomAssemblyValues "article.tex" "fnv1a64:cb79f91723da6ded" with GapCoalgebraHomAssemblyValues.vocabulary
