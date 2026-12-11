import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structures and properties of a category: zero morphisms, preadditive, monoidal, abelian, and limits of the usual shapes.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryClasses/article.tex --lean tests/GapCategoryClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryClasses "article.tex" "fnv1a64:cc3d015cc440dd95" with GapCategoryClasses.vocabulary
