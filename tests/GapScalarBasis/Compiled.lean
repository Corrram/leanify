import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Basis vectors and extended scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalarBasis/article.tex --lean tests/GapScalarBasis/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalarBasis.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalarBasis "article.tex" "fnv1a64:928d795a45b3971f" with GapScalarBasis.vocabulary
