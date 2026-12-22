import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in a pulled back covering sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverArrowsUnderPullback/article.tex --lean tests/GapCoverArrowsUnderPullback/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverArrowsUnderPullback.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverArrowsUnderPullback "article.tex" "fnv1a64:52347461f969f2ec" with GapCoverArrowsUnderPullback.vocabulary
