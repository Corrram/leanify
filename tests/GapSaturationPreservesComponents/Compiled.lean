import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Saturation preserves the original components.
Regenerate the pin with

    lake exe leanify prepare tests/GapSaturationPreservesComponents/article.tex --lean tests/GapSaturationPreservesComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSaturationPreservesComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSaturationPreservesComponents "article.tex" "fnv1a64:9a79036a37cf9fb4" with GapSaturationPreservesComponents.vocabulary
