import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the unit on homological complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiComplexUnitNaturality/article.tex --lean tests/GapKaroubiComplexUnitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiComplexUnitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiComplexUnitNaturality "article.tex" "fnv1a64:f641426992a7d9db" with GapKaroubiComplexUnitNaturality.vocabulary
