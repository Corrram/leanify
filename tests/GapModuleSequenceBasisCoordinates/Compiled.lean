import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bases of extensions and endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSequenceBasisCoordinates/article.tex --lean tests/GapModuleSequenceBasisCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSequenceBasisCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSequenceBasisCoordinates "article.tex" "fnv1a64:b6efb59365774413" with GapModuleSequenceBasisCoordinates.vocabulary
