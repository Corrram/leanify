import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cotangent homology of formally smooth presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmoothExtensionModels/article.tex --lean tests/GapSmoothExtensionModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmoothExtensionModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmoothExtensionModels "article.tex" "fnv1a64:d417781c53607309" with GapSmoothExtensionModels.vocabulary
