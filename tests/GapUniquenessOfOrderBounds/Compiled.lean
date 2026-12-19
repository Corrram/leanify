import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of order bounds.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniquenessOfOrderBounds/article.tex --lean tests/GapUniquenessOfOrderBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniquenessOfOrderBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniquenessOfOrderBounds "article.tex" "fnv1a64:edc9f0c3fc2dc966" with GapUniquenessOfOrderBounds.vocabulary
