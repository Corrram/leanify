import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Frobenius on finite extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteExtensionFrobenius/article.tex --lean tests/GapFiniteExtensionFrobenius/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteExtensionFrobenius.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteExtensionFrobenius "article.tex" "fnv1a64:64fbbf2e2db7975e" with GapFiniteExtensionFrobenius.vocabulary
