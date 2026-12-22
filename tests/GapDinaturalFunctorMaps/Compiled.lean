import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of ends and coends.
Regenerate the pin with

    lake exe leanify prepare tests/GapDinaturalFunctorMaps/article.tex --lean tests/GapDinaturalFunctorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDinaturalFunctorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDinaturalFunctorMaps "article.tex" "fnv1a64:09132755a1714300" with GapDinaturalFunctorMaps.vocabulary
