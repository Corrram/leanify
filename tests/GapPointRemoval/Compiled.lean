import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Removing a distinguished point.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointRemoval/article.tex --lean tests/GapPointRemoval/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointRemoval.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointRemoval "article.tex" "fnv1a64:bd42d9d1a2f25ca6" with GapPointRemoval.vocabulary
