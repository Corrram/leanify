import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shrinking the domain of a rational map.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalRestrictions/article.tex --lean tests/GapRationalRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalRestrictions "article.tex" "fnv1a64:307d813d7ffb2033" with GapRationalRestrictions.vocabulary
