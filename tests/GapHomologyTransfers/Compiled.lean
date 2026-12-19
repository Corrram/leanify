import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along short complex maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyTransfers/article.tex --lean tests/GapHomologyTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyTransfers "article.tex" "fnv1a64:1fa956023f237da0" with GapHomologyTransfers.vocabulary
