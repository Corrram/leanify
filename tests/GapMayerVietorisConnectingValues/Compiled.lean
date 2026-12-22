import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The middle arrow of the Mayer Vietoris sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisConnectingValues/article.tex --lean tests/GapMayerVietorisConnectingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisConnectingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisConnectingValues "article.tex" "fnv1a64:035972795e05f83c" with GapMayerVietorisConnectingValues.vocabulary
