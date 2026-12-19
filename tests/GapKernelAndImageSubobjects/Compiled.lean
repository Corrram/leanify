import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernel inclusions and image factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelAndImageSubobjects/article.tex --lean tests/GapKernelAndImageSubobjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelAndImageSubobjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelAndImageSubobjects "article.tex" "fnv1a64:34d4affb53e15d76" with GapKernelAndImageSubobjects.vocabulary
