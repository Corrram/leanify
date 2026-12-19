import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying set of a submonoid functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidFunctorUnderlyingValues/article.tex --lean tests/GapSubmonoidFunctorUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidFunctorUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidFunctorUnderlyingValues "article.tex" "fnv1a64:4ac8fafe5fe25b28" with GapSubmonoidFunctorUnderlyingValues.vocabulary
