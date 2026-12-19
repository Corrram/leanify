import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors on subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectFunctorActions/article.tex --lean tests/GapSubobjectFunctorActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectFunctorActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectFunctorActions "article.tex" "fnv1a64:c6d971745b729442" with GapSubobjectFunctorActions.vocabulary
