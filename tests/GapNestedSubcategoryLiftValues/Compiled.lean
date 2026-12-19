import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a lift into nested full subcategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedSubcategoryLiftValues/article.tex --lean tests/GapNestedSubcategoryLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedSubcategoryLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedSubcategoryLiftValues "article.tex" "fnv1a64:2af3e399724d96cb" with GapNestedSubcategoryLiftValues.vocabulary
