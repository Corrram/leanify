import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object map from the category of representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetCategoryRepresentativeValues/article.tex --lean tests/GapSetCategoryRepresentativeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetCategoryRepresentativeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetCategoryRepresentativeValues "article.tex" "fnv1a64:ca989fa4d3fa499a" with GapSetCategoryRepresentativeValues.vocabulary
