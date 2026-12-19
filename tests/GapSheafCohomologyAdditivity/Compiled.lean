import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheaf cohomology preserves sums of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafCohomologyAdditivity/article.tex --lean tests/GapSheafCohomologyAdditivity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafCohomologyAdditivity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafCohomologyAdditivity "article.tex" "fnv1a64:f50ba9babdbf0c3a" with GapSheafCohomologyAdditivity.vocabulary
