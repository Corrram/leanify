import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cycle and opcycle maps after extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedHomologyMaps/article.tex --lean tests/GapExtendedHomologyMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedHomologyMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedHomologyMaps "article.tex" "fnv1a64:918f23415d137241" with GapExtendedHomologyMaps.vocabulary
