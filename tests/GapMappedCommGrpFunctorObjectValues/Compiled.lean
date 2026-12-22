import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a commutative group object by a left exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedCommGrpFunctorObjectValues/article.tex --lean tests/GapMappedCommGrpFunctorObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedCommGrpFunctorObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedCommGrpFunctorObjectValues "article.tex" "fnv1a64:5b3fa596bcc97ba5" with GapMappedCommGrpFunctorObjectValues.vocabulary
