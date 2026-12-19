import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Horizontal composition preserves identity two-cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalEnrichedIdentities/article.tex --lean tests/GapHorizontalEnrichedIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalEnrichedIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalEnrichedIdentities "article.tex" "fnv1a64:b6b7add6f93047ea" with GapHorizontalEnrichedIdentities.vocabulary
