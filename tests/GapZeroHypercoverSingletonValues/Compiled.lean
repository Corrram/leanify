import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The singleton hypercover of a covering arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroHypercoverSingletonValues/article.tex --lean tests/GapZeroHypercoverSingletonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroHypercoverSingletonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroHypercoverSingletonValues "article.tex" "fnv1a64:f5d655ecddfd6643" with GapZeroHypercoverSingletonValues.vocabulary
