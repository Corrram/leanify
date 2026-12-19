import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturally isomorphic functors give equal maps on subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectFunctorDescent/article.tex --lean tests/GapSubobjectFunctorDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectFunctorDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectFunctorDescent "article.tex" "fnv1a64:b68b4173de232e7d" with GapSubobjectFunctorDescent.vocabulary
