import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cusp width and strict periods.
Regenerate the pin with

    lake exe leanify prepare tests/GapCuspWidths/article.tex --lean tests/GapCuspWidths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCuspWidths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCuspWidths "article.tex" "fnv1a64:70eb469d464e6e78" with GapCuspWidths.vocabulary
