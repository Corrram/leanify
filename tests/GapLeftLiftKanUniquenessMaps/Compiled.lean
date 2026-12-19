import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the left lift with the Kan property.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftKanUniquenessMaps/article.tex --lean tests/GapLeftLiftKanUniquenessMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftKanUniquenessMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftKanUniquenessMaps "article.tex" "fnv1a64:ab15bfa6cf7ec461" with GapLeftLiftKanUniquenessMaps.vocabulary
