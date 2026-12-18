import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing indices in dependent sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedReparametrization/article.tex --lean tests/GapIndexedReparametrization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedReparametrization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedReparametrization "article.tex" "fnv1a64:d16d3f9536762b7a" with GapIndexedReparametrization.vocabulary
