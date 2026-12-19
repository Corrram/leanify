import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): NonUnitalRingHomCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonUnitalRingHomCompositionAssembly/article.tex --lean tests/GapNonUnitalRingHomCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonUnitalRingHomCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonUnitalRingHomCompositionAssembly "article.tex" "fnv1a64:4a47d6a89246ccc1" with GapNonUnitalRingHomCompositionAssembly.vocabulary
