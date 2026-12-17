import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coefficient rings and graded algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraModels/article.tex --lean tests/GapAlgebraModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraModels "article.tex" "fnv1a64:52c3f9340096ec0b" with GapAlgebraModels.vocabulary
