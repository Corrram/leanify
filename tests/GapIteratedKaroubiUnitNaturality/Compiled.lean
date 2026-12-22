import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the unit for iterated idempotent completion.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedKaroubiUnitNaturality/article.tex --lean tests/GapIteratedKaroubiUnitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedKaroubiUnitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedKaroubiUnitNaturality "article.tex" "fnv1a64:8bee3f41e3f099d1" with GapIteratedKaroubiUnitNaturality.vocabulary
