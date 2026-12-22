import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complementary variables and localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplementaryDifferentials/article.tex --lean tests/GapComplementaryDifferentials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplementaryDifferentials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplementaryDifferentials "article.tex" "fnv1a64:47eb619a4e3bf0e0" with GapComplementaryDifferentials.vocabulary
