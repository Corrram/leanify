import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a vertical composite of oplax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposedOplaxComponents/article.tex --lean tests/GapComposedOplaxComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposedOplaxComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposedOplaxComponents "article.tex" "fnv1a64:dce8c43d5a1ab9f6" with GapComposedOplaxComponents.vocabulary
