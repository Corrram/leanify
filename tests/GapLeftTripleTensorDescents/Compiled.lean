import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triple graded tensors with left association.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftTripleTensorDescents/article.tex --lean tests/GapLeftTripleTensorDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftTripleTensorDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftTripleTensorDescents "article.tex" "fnv1a64:bde6d9e1973a0c66" with GapLeftTripleTensorDescents.vocabulary
