import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of constant coproduct comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantCoproductComparisons/article.tex --lean tests/GapConstantCoproductComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantCoproductComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantCoproductComparisons "article.tex" "fnv1a64:ed58e955947beb01" with GapConstantCoproductComparisons.vocabulary
