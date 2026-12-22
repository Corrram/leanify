import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward component of a modification isomorphism between lax transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorLaxModificationIsoComponents/article.tex --lean tests/GapOplaxFunctorLaxModificationIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorLaxModificationIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorLaxModificationIsoComponents "article.tex" "fnv1a64:c343e6132c17e72d" with GapOplaxFunctorLaxModificationIsoComponents.vocabulary
