import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial and terminal rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingUniversalObjects/article.tex --lean tests/GapRingUniversalObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingUniversalObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingUniversalObjects "article.tex" "fnv1a64:d4d862ad6657e46b" with GapRingUniversalObjects.vocabulary
