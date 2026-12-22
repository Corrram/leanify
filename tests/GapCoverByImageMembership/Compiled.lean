import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows through images lie in the image sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverByImageMembership/article.tex --lean tests/GapCoverByImageMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverByImageMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverByImageMembership "article.tex" "fnv1a64:09f96ba8459a77b9" with GapCoverByImageMembership.vocabulary
