import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering costructured morphisms from their product.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredProductMorphismRecovery/article.tex --lean tests/GapCostructuredProductMorphismRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredProductMorphismRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredProductMorphismRecovery "article.tex" "fnv1a64:7de604cb2a78b0d4" with GapCostructuredProductMorphismRecovery.vocabulary
