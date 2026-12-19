import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equalizer condition at a single map.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelPairPresheaves/article.tex --lean tests/GapKernelPairPresheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelPairPresheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelPairPresheaves "article.tex" "fnv1a64:caf5bbc063c75bf6" with GapKernelPairPresheaves.vocabulary
