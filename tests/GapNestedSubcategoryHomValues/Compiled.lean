import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of morphisms in a nested full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedSubcategoryHomValues/article.tex --lean tests/GapNestedSubcategoryHomValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedSubcategoryHomValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedSubcategoryHomValues "article.tex" "fnv1a64:4f475de7f5a0497f" with GapNestedSubcategoryHomValues.vocabulary
