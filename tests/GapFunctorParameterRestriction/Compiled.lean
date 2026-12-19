import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a family of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorParameterRestriction/article.tex --lean tests/GapFunctorParameterRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorParameterRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorParameterRestriction "article.tex" "fnv1a64:2a4c76685cb43e32" with GapFunctorParameterRestriction.vocabulary
