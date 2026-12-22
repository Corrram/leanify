import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Carriers of nonunital star subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalStarCarriers/article.tex --lean tests/GapNonunitalStarCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalStarCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalStarCarriers "article.tex" "fnv1a64:493843003b7f0260" with GapNonunitalStarCarriers.vocabulary
