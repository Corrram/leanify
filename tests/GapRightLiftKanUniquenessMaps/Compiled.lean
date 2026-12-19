import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the right lift with the Kan property.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftKanUniquenessMaps/article.tex --lean tests/GapRightLiftKanUniquenessMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftKanUniquenessMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftKanUniquenessMaps "article.tex" "fnv1a64:faaa8356b21f32d2" with GapRightLiftKanUniquenessMaps.vocabulary
