import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal property of differentials.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaehlerUniversalMaps/article.tex --lean tests/GapKaehlerUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaehlerUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaehlerUniversalMaps "article.tex" "fnv1a64:dbd2906473f86780" with GapKaehlerUniversalMaps.vocabulary
