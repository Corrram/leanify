import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image of a path under the free inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreePathInclusionValues/article.tex --lean tests/GapFreePathInclusionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreePathInclusionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreePathInclusionValues "article.tex" "fnv1a64:613069475a41ca6e" with GapFreePathInclusionValues.vocabulary
