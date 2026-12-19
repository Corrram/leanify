import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting symmetric functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricPairLifts/article.tex --lean tests/GapSymmetricPairLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricPairLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricPairLifts "article.tex" "fnv1a64:990b09145a37ab43" with GapSymmetricPairLifts.vocabulary
