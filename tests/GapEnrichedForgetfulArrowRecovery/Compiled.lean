import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a morphism after forgetting enrichment.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedForgetfulArrowRecovery/article.tex --lean tests/GapEnrichedForgetfulArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedForgetfulArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedForgetfulArrowRecovery "article.tex" "fnv1a64:0ac23a1468e08ce6" with GapEnrichedForgetfulArrowRecovery.vocabulary
