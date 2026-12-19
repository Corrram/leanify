import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a functor by adjoining either endpoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedEndpointFunctorValues/article.tex --lean tests/GapAdjoinedEndpointFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedEndpointFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedEndpointFunctorValues "article.tex" "fnv1a64:b9b3ea1dd868a18b" with GapAdjoinedEndpointFunctorValues.vocabulary
