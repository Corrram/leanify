import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triple totalization with left association.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftTripleTotalDescent/article.tex --lean tests/GapLeftTripleTotalDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftTripleTotalDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftTripleTotalDescent "article.tex" "fnv1a64:1bba5e65823f5429" with GapLeftTripleTotalDescent.vocabulary
