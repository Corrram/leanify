import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentation sizes, order maps and weights.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationCounts/article.tex --lean tests/GapPresentationCounts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationCounts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationCounts "article.tex" "fnv1a64:a383087357bbd3b2" with GapPresentationCounts.vocabulary
