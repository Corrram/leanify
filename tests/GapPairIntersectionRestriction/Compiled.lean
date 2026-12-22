import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of restriction to the second index with identity maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairIntersectionRestriction/article.tex --lean tests/GapPairIntersectionRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairIntersectionRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairIntersectionRestriction "article.tex" "fnv1a64:83752ae7308716ac" with GapPairIntersectionRestriction.vocabulary
