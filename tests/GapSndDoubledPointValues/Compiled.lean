import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the first of two identical base points.
Regenerate the pin with

    lake exe leanify prepare tests/GapSndDoubledPointValues/article.tex --lean tests/GapSndDoubledPointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSndDoubledPointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSndDoubledPointValues "article.tex" "fnv1a64:af287ccfc1f0c5f4" with GapSndDoubledPointValues.vocabulary
