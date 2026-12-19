import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels and quotients under localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelQuotientLocalization/article.tex --lean tests/GapKernelQuotientLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelQuotientLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelQuotientLocalization "article.tex" "fnv1a64:0bc0d2a2c126dbef" with GapKernelQuotientLocalization.vocabulary
