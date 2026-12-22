import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension of the projective resolution to integer degrees.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveExtendedAugmentation/article.tex --lean tests/GapProjectiveExtendedAugmentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveExtendedAugmentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveExtendedAugmentation "article.tex" "fnv1a64:bb2165fa890424a0" with GapProjectiveExtendedAugmentation.vocabulary
