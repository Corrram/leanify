import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Orthogonality on full subcategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedTruncationOrthogonality/article.tex --lean tests/GapInducedTruncationOrthogonality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedTruncationOrthogonality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedTruncationOrthogonality "article.tex" "fnv1a64:1e61290029848b91" with GapInducedTruncationOrthogonality.vocabulary
