import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graph maps induced by injections.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphImageMaps/article.tex --lean tests/GapGraphImageMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphImageMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphImageMaps "article.tex" "fnv1a64:301f52c757b7d19a" with GapGraphImageMaps.vocabulary
