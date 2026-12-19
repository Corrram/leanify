import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): SubgroupIntersectionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubgroupIntersectionAssembly/article.tex --lean tests/GapSubgroupIntersectionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubgroupIntersectionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubgroupIntersectionAssembly "article.tex" "fnv1a64:2c75b70b0b379bfe" with GapSubgroupIntersectionAssembly.vocabulary
