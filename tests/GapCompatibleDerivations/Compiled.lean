import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility along a structure map.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleDerivations/article.tex --lean tests/GapCompatibleDerivations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleDerivations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleDerivations "article.tex" "fnv1a64:372acc7d8b50ec6c" with GapCompatibleDerivations.vocabulary
