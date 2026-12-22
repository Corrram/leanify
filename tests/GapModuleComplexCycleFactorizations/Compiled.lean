import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The map to cycles in a short complex of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleComplexCycleFactorizations/article.tex --lean tests/GapModuleComplexCycleFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleComplexCycleFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleComplexCycleFactorizations "article.tex" "fnv1a64:02e9091d0bc48b44" with GapModuleComplexCycleFactorizations.vocabulary
