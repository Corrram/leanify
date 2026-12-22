import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The sieve attached to a family covering the terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopCoverObjectSieveValues/article.tex --lean tests/GapTopCoverObjectSieveValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopCoverObjectSieveValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopCoverObjectSieveValues "article.tex" "fnv1a64:df2a27deeac500eb" with GapTopCoverObjectSieveValues.vocabulary
