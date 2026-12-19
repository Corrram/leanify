import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping out of an object along a restricted morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomOverSheafComponents/article.tex --lean tests/GapHomOverSheafComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomOverSheafComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomOverSheafComponents "article.tex" "fnv1a64:8b884e499593aa6f" with GapHomOverSheafComponents.vocabulary
