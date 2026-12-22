import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ordinary representable map into a sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveOrdinaryCompositionValues/article.tex --lean tests/GapSieveOrdinaryCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveOrdinaryCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveOrdinaryCompositionValues "article.tex" "fnv1a64:5b44fc4773b40cd3" with GapSieveOrdinaryCompositionValues.vocabulary
