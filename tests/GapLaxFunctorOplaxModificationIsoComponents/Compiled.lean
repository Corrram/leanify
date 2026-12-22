import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward component of a modification isomorphism between oplax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorOplaxModificationIsoComponents/article.tex --lean tests/GapLaxFunctorOplaxModificationIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorOplaxModificationIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorOplaxModificationIsoComponents "article.tex" "fnv1a64:9aae4248308eef3a" with GapLaxFunctorOplaxModificationIsoComponents.vocabulary
