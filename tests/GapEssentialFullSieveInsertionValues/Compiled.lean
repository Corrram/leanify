import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of sieves along an essentially surjective full functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapEssentialFullSieveInsertionValues/article.tex --lean tests/GapEssentialFullSieveInsertionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEssentialFullSieveInsertionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEssentialFullSieveInsertionValues "article.tex" "fnv1a64:48555712e105d130" with GapEssentialFullSieveInsertionValues.vocabulary
