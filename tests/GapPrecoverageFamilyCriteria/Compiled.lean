import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in the covering family of a precoverage.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverageFamilyCriteria/article.tex --lean tests/GapPrecoverageFamilyCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverageFamilyCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverageFamilyCriteria "article.tex" "fnv1a64:6f98f7352438f46c" with GapPrecoverageFamilyCriteria.vocabulary
