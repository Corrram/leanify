import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying point of a subset inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubsetFunctorValues/article.tex --lean tests/GapSubsetFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubsetFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubsetFunctorValues "article.tex" "fnv1a64:bec31dbed7d061e0" with GapSubsetFunctorValues.vocabulary
