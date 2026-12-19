import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vanishing on both sides of the Mayer Vietoris connecting map.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisConnectingComposites/article.tex --lean tests/GapMayerVietorisConnectingComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisConnectingComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisConnectingComposites "article.tex" "fnv1a64:300a7f2e02a7145f" with GapMayerVietorisConnectingComposites.vocabulary
