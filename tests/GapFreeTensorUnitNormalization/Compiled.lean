import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normalization against the tensor unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeTensorUnitNormalization/article.tex --lean tests/GapFreeTensorUnitNormalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeTensorUnitNormalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeTensorUnitNormalization "article.tex" "fnv1a64:d2fe5444d06e7fd3" with GapFreeTensorUnitNormalization.vocabulary
