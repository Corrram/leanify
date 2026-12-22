import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Realizing condensed sets as spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedRealizations/article.tex --lean tests/GapCondensedRealizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedRealizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedRealizations "article.tex" "fnv1a64:99d2b04bd3ed9c42" with GapCondensedRealizations.vocabulary
