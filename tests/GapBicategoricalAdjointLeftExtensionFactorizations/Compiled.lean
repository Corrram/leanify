import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization for an adjoint whiskered left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalAdjointLeftExtensionFactorizations/article.tex --lean tests/GapBicategoricalAdjointLeftExtensionFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalAdjointLeftExtensionFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalAdjointLeftExtensionFactorizations "article.tex" "fnv1a64:6cfa803c50d7a34e" with GapBicategoricalAdjointLeftExtensionFactorizations.vocabulary
