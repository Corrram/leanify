import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of maps on isomorphism classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassFunctorCompositionValues/article.tex --lean tests/GapClassFunctorCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassFunctorCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassFunctorCompositionValues "article.tex" "fnv1a64:f9ad9d1a1493f269" with GapClassFunctorCompositionValues.vocabulary
