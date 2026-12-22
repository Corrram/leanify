import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization for a commuting whiskered left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalCommutingLeftExtensionFactorizations/article.tex --lean tests/GapBicategoricalCommutingLeftExtensionFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalCommutingLeftExtensionFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalCommutingLeftExtensionFactorizations "article.tex" "fnv1a64:8f5864279b3c2290" with GapBicategoricalCommutingLeftExtensionFactorizations.vocabulary
