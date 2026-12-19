import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The associator of oplax transformations between lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorOplaxAssociatorComponents/article.tex --lean tests/GapLaxFunctorOplaxAssociatorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorOplaxAssociatorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorOplaxAssociatorComponents "article.tex" "fnv1a64:bdfb76147887a164" with GapLaxFunctorOplaxAssociatorComponents.vocabulary
