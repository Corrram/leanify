import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through an injective kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveKernelFactorizations/article.tex --lean tests/GapInjectiveKernelFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveKernelFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveKernelFactorizations "article.tex" "fnv1a64:86540564e841d054" with GapInjectiveKernelFactorizations.vocabulary
