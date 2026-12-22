import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward component of a modification isomorphism between lax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorLaxModificationIsoComponents/article.tex --lean tests/GapLaxFunctorLaxModificationIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorLaxModificationIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorLaxModificationIsoComponents "article.tex" "fnv1a64:49a0574910281de5" with GapLaxFunctorLaxModificationIsoComponents.vocabulary
