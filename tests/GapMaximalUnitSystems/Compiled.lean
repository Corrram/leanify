import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units of maximal rank.
Regenerate the pin with

    lake exe leanify prepare tests/GapMaximalUnitSystems/article.tex --lean tests/GapMaximalUnitSystems/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMaximalUnitSystems.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMaximalUnitSystems "article.tex" "fnv1a64:797932044b6ba5a8" with GapMaximalUnitSystems.vocabulary
