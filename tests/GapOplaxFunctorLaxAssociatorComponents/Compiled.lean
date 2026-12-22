import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The associator of lax transformations between oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorLaxAssociatorComponents/article.tex --lean tests/GapOplaxFunctorLaxAssociatorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorLaxAssociatorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorLaxAssociatorComponents "article.tex" "fnv1a64:da5e9b8d16274a22" with GapOplaxFunctorLaxAssociatorComponents.vocabulary
