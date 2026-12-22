import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernel of an additive action map.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveActionKernels/article.tex --lean tests/GapAdditiveActionKernels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveActionKernels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveActionKernels "article.tex" "fnv1a64:453d6b876bf77308" with GapAdditiveActionKernels.vocabulary
