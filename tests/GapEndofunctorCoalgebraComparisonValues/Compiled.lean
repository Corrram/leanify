import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying counit of the equivalence between algebras and coalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorCoalgebraComparisonValues/article.tex --lean tests/GapEndofunctorCoalgebraComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorCoalgebraComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorCoalgebraComparisonValues "article.tex" "fnv1a64:7f8a3955d7215847" with GapEndofunctorCoalgebraComparisonValues.vocabulary
