import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): SubalgebraIntersectionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubalgebraIntersectionAssembly/article.tex --lean tests/GapSubalgebraIntersectionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubalgebraIntersectionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubalgebraIntersectionAssembly "article.tex" "fnv1a64:b2d6671996f95900" with GapSubalgebraIntersectionAssembly.vocabulary
