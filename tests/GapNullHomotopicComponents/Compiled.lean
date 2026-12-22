import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Null homotopic cochain maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapNullHomotopicComponents/article.tex --lean tests/GapNullHomotopicComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNullHomotopicComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNullHomotopicComponents "article.tex" "fnv1a64:e0e6da0d8e58520e" with GapNullHomotopicComponents.vocabulary
