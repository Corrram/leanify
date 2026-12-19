import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflection of a gluing overlap.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflectedGluingOverlapValues/article.tex --lean tests/GapReflectedGluingOverlapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflectedGluingOverlapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflectedGluingOverlapValues "article.tex" "fnv1a64:6807c74ad10240b0" with GapReflectedGluingOverlapValues.vocabulary
