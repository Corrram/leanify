import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial presentations from power bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootPowerBasisModels/article.tex --lean tests/GapRootPowerBasisModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootPowerBasisModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootPowerBasisModels "article.tex" "fnv1a64:a23710bcca1998cc" with GapRootPowerBasisModels.vocabulary
