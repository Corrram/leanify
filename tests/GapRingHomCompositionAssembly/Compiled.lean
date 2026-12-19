import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): RingHomCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingHomCompositionAssembly/article.tex --lean tests/GapRingHomCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingHomCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingHomCompositionAssembly "article.tex" "fnv1a64:9ea8bdbf6325e255" with GapRingHomCompositionAssembly.vocabulary
