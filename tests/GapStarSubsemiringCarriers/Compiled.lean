import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Star subsemiring carriers.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarSubsemiringCarriers/article.tex --lean tests/GapStarSubsemiringCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarSubsemiringCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarSubsemiringCarriers "article.tex" "fnv1a64:87e044e12b973785" with GapStarSubsemiringCarriers.vocabulary
