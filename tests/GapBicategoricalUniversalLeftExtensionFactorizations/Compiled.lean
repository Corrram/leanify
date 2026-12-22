import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization for a uniquely factored left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalUniversalLeftExtensionFactorizations/article.tex --lean tests/GapBicategoricalUniversalLeftExtensionFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalUniversalLeftExtensionFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalUniversalLeftExtensionFactorizations "article.tex" "fnv1a64:1378d279f9248a2a" with GapBicategoricalUniversalLeftExtensionFactorizations.vocabulary
