import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the pointwise right Kan counit witness.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanCounitUniquenessValues/article.tex --lean tests/GapRightKanCounitUniquenessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanCounitUniquenessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanCounitUniquenessValues "article.tex" "fnv1a64:7a09533c18f51ec5" with GapRightKanCounitUniquenessValues.vocabulary
