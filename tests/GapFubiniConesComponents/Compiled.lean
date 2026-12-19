import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The maps between the chosen limit points.
Regenerate the pin with

    lake exe leanify prepare tests/GapFubiniConesComponents/article.tex --lean tests/GapFubiniConesComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFubiniConesComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFubiniConesComponents "article.tex" "fnv1a64:241d4a5bfea257d0" with GapFubiniConesComponents.vocabulary
