import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ordinary functor underlying an enriched identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedIdentityFunctorValues/article.tex --lean tests/GapEnrichedIdentityFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedIdentityFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedIdentityFunctorValues "article.tex" "fnv1a64:6c9d97d7503cb530" with GapEnrichedIdentityFunctorValues.vocabulary
