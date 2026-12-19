import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): RingEquivCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingEquivCompositionAssembly/article.tex --lean tests/GapRingEquivCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingEquivCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingEquivCompositionAssembly "article.tex" "fnv1a64:34caa6d53004f273" with GapRingEquivCompositionAssembly.vocabulary
