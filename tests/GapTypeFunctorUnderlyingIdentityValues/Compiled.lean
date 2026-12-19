import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying function of identity in the category of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeFunctorUnderlyingIdentityValues/article.tex --lean tests/GapTypeFunctorUnderlyingIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeFunctorUnderlyingIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeFunctorUnderlyingIdentityValues "article.tex" "fnv1a64:8a6692c9bc11f3b7" with GapTypeFunctorUnderlyingIdentityValues.vocabulary
