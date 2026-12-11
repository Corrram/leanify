import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Further properties of a category and of its objects: each is bound and translated to its class of Mathlib.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryClasses2/article.tex --lean tests/GapCategoryClasses2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryClasses2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryClasses2 "article.tex" "fnv1a64:20eea3221eea60e6" with GapCategoryClasses2.vocabulary
