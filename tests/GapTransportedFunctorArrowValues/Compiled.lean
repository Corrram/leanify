import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow map for a functor with replaced objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedFunctorArrowValues/article.tex --lean tests/GapTransportedFunctorArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedFunctorArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedFunctorArrowValues "article.tex" "fnv1a64:8e81db9a6992155f" with GapTransportedFunctorArrowValues.vocabulary
