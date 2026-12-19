import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced free groupoid functor on a vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidFunctorObjectValues/article.tex --lean tests/GapFreeGroupoidFunctorObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidFunctorObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidFunctorObjectValues "article.tex" "fnv1a64:bbefa349a5365d7b" with GapFreeGroupoidFunctorObjectValues.vocabulary
