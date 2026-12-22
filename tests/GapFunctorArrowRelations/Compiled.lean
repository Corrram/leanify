import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows with the same image are related.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorArrowRelations/article.tex --lean tests/GapFunctorArrowRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorArrowRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorArrowRelations "article.tex" "fnv1a64:ed618b7ba14478df" with GapFunctorArrowRelations.vocabulary
