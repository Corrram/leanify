import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classes and exact sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafClasses/article.tex --lean tests/GapSheafClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafClasses "article.tex" "fnv1a64:0a8659d8937e5db9" with GapSheafClasses.vocabulary
