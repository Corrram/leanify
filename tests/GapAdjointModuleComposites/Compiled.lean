import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition on the adjoint module.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointModuleComposites/article.tex --lean tests/GapAdjointModuleComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointModuleComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointModuleComposites "article.tex" "fnv1a64:445d5af7a4933e43" with GapAdjointModuleComposites.vocabulary
