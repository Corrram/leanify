import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary Witt vectors and the two-adic integers.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittPadicComparisons/article.tex --lean tests/GapWittPadicComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittPadicComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittPadicComparisons "article.tex" "fnv1a64:cb4d0bdd1f528783" with GapWittPadicComparisons.vocabulary
