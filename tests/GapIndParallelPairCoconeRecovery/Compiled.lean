import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The source and target cocones of the canonical parallel presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndParallelPairCoconeRecovery/article.tex --lean tests/GapIndParallelPairCoconeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndParallelPairCoconeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndParallelPairCoconeRecovery "article.tex" "fnv1a64:fbe576450b690437" with GapIndParallelPairCoconeRecovery.vocabulary
