import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of the right Kan extension functor comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanFunctorProjections/article.tex --lean tests/GapRightKanFunctorProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanFunctorProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanFunctorProjections "article.tex" "fnv1a64:c840d8b514bd2c4b" with GapRightKanFunctorProjections.vocabulary
