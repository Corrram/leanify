import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a group object by a left exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedGrpFunctorObjectValues/article.tex --lean tests/GapMappedGrpFunctorObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedGrpFunctorObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedGrpFunctorObjectValues "article.tex" "fnv1a64:9fd3f7bc939df717" with GapMappedGrpFunctorObjectValues.vocabulary
