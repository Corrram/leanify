import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Horizontal composition preserves identity two-cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalOrdinaryIdentities/article.tex --lean tests/GapHorizontalOrdinaryIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalOrdinaryIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalOrdinaryIdentities "article.tex" "fnv1a64:2ba8c89b80f8b147" with GapHorizontalOrdinaryIdentities.vocabulary
