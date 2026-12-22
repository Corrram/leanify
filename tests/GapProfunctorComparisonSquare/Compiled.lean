import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The naturality square of a map of profunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapProfunctorComparisonSquare/article.tex --lean tests/GapProfunctorComparisonSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProfunctorComparisonSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProfunctorComparisonSquare "article.tex" "fnv1a64:e514d9f5352a229c" with GapProfunctorComparisonSquare.vocabulary
