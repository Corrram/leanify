import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced map of degree one indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrehypercoverRefinementIndexValues/article.tex --lean tests/GapPrehypercoverRefinementIndexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrehypercoverRefinementIndexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrehypercoverRefinementIndexValues "article.tex" "fnv1a64:a2fa799857bc921d" with GapPrehypercoverRefinementIndexValues.vocabulary
