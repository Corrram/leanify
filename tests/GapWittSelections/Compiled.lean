import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Selection of Witt coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittSelections/article.tex --lean tests/GapWittSelections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittSelections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittSelections "article.tex" "fnv1a64:ecc4f17957b95554" with GapWittSelections.vocabulary
