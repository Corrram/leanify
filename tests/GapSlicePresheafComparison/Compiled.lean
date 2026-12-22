import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The slice equivalence acts by restricted Yoneda.
Regenerate the pin with

    lake exe leanify prepare tests/GapSlicePresheafComparison/article.tex --lean tests/GapSlicePresheafComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSlicePresheafComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSlicePresheafComparison "article.tex" "fnv1a64:84613896dbf5469a" with GapSlicePresheafComparison.vocabulary
