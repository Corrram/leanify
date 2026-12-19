import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentiating inverse polar coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolarDifferentials/article.tex --lean tests/GapPolarDifferentials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolarDifferentials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolarDifferentials "article.tex" "fnv1a64:46330d1c2ca3ce2d" with GapPolarDifferentials.vocabulary
