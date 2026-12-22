import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernel classes of an algebra extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionKernelClasses/article.tex --lean tests/GapExtensionKernelClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionKernelClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionKernelClasses "article.tex" "fnv1a64:a02df16ca8065da0" with GapExtensionKernelClasses.vocabulary
