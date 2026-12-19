import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Building formal products and sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeMagmaAssembly/article.tex --lean tests/GapFreeMagmaAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeMagmaAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeMagmaAssembly "article.tex" "fnv1a64:5dfc2359e0e3dd97" with GapFreeMagmaAssembly.vocabulary
