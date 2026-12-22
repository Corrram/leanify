import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The associator of lax transformations between lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorLaxAssociatorComponents/article.tex --lean tests/GapLaxFunctorLaxAssociatorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorLaxAssociatorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorLaxAssociatorComponents "article.tex" "fnv1a64:066f1bb74c89f135" with GapLaxFunctorLaxAssociatorComponents.vocabulary
