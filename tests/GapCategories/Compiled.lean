import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms of a category as a sort indexed by their source and target: the Lean statements bind them at X ⟶ Y.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategories/article.tex --lean tests/GapCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategories "article.tex" "fnv1a64:dd9c3719eb5ebd78" with GapCategories.vocabulary
