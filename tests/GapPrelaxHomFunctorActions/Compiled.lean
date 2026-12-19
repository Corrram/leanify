import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action on two cells of a prelax functor built from hom functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrelaxHomFunctorActions/article.tex --lean tests/GapPrelaxHomFunctorActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrelaxHomFunctorActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrelaxHomFunctorActions "article.tex" "fnv1a64:b321cf11835c3122" with GapPrelaxHomFunctorActions.vocabulary
