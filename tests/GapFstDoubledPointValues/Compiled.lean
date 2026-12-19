import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the second of two identical base points.
Regenerate the pin with

    lake exe leanify prepare tests/GapFstDoubledPointValues/article.tex --lean tests/GapFstDoubledPointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFstDoubledPointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFstDoubledPointValues "article.tex" "fnv1a64:5b79fd97b2a43a7a" with GapFstDoubledPointValues.vocabulary
