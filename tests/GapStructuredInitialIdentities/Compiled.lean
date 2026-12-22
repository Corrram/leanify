import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity endomorphism at an initial structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredInitialIdentities/article.tex --lean tests/GapStructuredInitialIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredInitialIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredInitialIdentities "article.tex" "fnv1a64:096545a96b0d7300" with GapStructuredInitialIdentities.vocabulary
