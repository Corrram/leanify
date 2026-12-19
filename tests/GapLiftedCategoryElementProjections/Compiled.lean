import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a lifted limit element.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedCategoryElementProjections/article.tex --lean tests/GapLiftedCategoryElementProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedCategoryElementProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedCategoryElementProjections "article.tex" "fnv1a64:9a16fc9ed695ccfc" with GapLiftedCategoryElementProjections.vocabulary
