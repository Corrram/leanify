import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object map of the functor induced by a functorial function.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorialObjectValues/article.tex --lean tests/GapFunctorialObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorialObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorialObjectValues "article.tex" "fnv1a64:a14df885bd1511fa" with GapFunctorialObjectValues.vocabulary
