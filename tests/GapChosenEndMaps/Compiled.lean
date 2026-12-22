import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of ends and coends.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenEndMaps/article.tex --lean tests/GapChosenEndMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenEndMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenEndMaps "article.tex" "fnv1a64:aee76bd3df2e7378" with GapChosenEndMaps.vocabulary
