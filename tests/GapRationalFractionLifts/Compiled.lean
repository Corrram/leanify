import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending polynomial embeddings to fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalFractionLifts/article.tex --lean tests/GapRationalFractionLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalFractionLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalFractionLifts "article.tex" "fnv1a64:fad20c28133eada7" with GapRationalFractionLifts.vocabulary
