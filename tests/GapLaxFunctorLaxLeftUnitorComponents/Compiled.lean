import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left unit of lax transformations between lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorLaxLeftUnitorComponents/article.tex --lean tests/GapLaxFunctorLaxLeftUnitorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorLaxLeftUnitorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorLaxLeftUnitorComponents "article.tex" "fnv1a64:aa87e2794af7f75a" with GapLaxFunctorLaxLeftUnitorComponents.vocabulary
