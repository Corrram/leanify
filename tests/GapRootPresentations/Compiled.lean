import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives for elements of a simple algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootPresentations/article.tex --lean tests/GapRootPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootPresentations "article.tex" "fnv1a64:344814c5b35ebfda" with GapRootPresentations.vocabulary
