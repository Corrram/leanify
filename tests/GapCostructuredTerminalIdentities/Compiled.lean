import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity endomorphism at a terminal costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredTerminalIdentities/article.tex --lean tests/GapCostructuredTerminalIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredTerminalIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredTerminalIdentities "article.tex" "fnv1a64:c61d3754b0258bf0" with GapCostructuredTerminalIdentities.vocabulary
