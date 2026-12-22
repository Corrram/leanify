import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a binary operation by bottom.
Regenerate the pin with

    lake exe leanify prepare tests/GapBottomPairMaps/article.tex --lean tests/GapBottomPairMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBottomPairMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBottomPairMaps "article.tex" "fnv1a64:bed8efadc98d865a" with GapBottomPairMaps.vocabulary
