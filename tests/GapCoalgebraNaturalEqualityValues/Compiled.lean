import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying comparison for equal coalgebra transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraNaturalEqualityValues/article.tex --lean tests/GapCoalgebraNaturalEqualityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraNaturalEqualityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraNaturalEqualityValues "article.tex" "fnv1a64:c136b3c06e44182e" with GapCoalgebraNaturalEqualityValues.vocabulary
