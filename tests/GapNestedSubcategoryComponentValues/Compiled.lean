import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the nested inclusion comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedSubcategoryComponentValues/article.tex --lean tests/GapNestedSubcategoryComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedSubcategoryComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedSubcategoryComponentValues "article.tex" "fnv1a64:89411a03c49d60b0" with GapNestedSubcategoryComponentValues.vocabulary
