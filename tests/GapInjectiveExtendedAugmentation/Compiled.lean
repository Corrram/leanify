import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension of the injective resolution to integer degrees.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveExtendedAugmentation/article.tex --lean tests/GapInjectiveExtendedAugmentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveExtendedAugmentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveExtendedAugmentation "article.tex" "fnv1a64:e12ed56c10c51a26" with GapInjectiveExtendedAugmentation.vocabulary
