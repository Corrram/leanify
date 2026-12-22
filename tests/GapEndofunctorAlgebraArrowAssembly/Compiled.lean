import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two endofunctor algebras and an arrow intertwining their structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorAlgebraArrowAssembly/article.tex --lean tests/GapEndofunctorAlgebraArrowAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorAlgebraArrowAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorAlgebraArrowAssembly "article.tex" "fnv1a64:fe1db84b93e7eda1" with GapEndofunctorAlgebraArrowAssembly.vocabulary
