import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local choices of top and bottom.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtremalPointRecursion/article.tex --lean tests/GapExtremalPointRecursion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtremalPointRecursion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtremalPointRecursion "article.tex" "fnv1a64:a1eb6c997d6ce78a" with GapExtremalPointRecursion.vocabulary
