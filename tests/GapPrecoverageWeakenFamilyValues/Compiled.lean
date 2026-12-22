import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The covering family for a finer precoverage.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverageWeakenFamilyValues/article.tex --lean tests/GapPrecoverageWeakenFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverageWeakenFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverageWeakenFamilyValues "article.tex" "fnv1a64:20b59a5bca376b88" with GapPrecoverageWeakenFamilyValues.vocabulary
