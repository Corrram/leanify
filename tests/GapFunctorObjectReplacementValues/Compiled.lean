import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A replacement of functor values by isomorphic objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorObjectReplacementValues/article.tex --lean tests/GapFunctorObjectReplacementValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorObjectReplacementValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorObjectReplacementValues "article.tex" "fnv1a64:ab1db41681e062b9" with GapFunctorObjectReplacementValues.vocabulary
