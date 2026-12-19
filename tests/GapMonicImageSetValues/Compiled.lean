import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The set corresponding to a monic in sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonicImageSetValues/article.tex --lean tests/GapMonicImageSetValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonicImageSetValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonicImageSetValues "article.tex" "fnv1a64:4978642f9f47abd5" with GapMonicImageSetValues.vocabulary
