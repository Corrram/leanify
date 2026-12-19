import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Incoming and outgoing stars after symmetrization.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricQuiverStars/article.tex --lean tests/GapSymmetricQuiverStars/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricQuiverStars.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricQuiverStars "article.tex" "fnv1a64:3d0f2e349ab08464" with GapSymmetricQuiverStars.vocabulary
