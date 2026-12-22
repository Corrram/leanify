import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposing limits and colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransposedCones/article.tex --lean tests/GapTransposedCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransposedCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransposedCones "article.tex" "fnv1a64:6f069e5b7e741002" with GapTransposedCones.vocabulary
