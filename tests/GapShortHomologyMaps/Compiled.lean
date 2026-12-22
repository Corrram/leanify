import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induced maps to and from homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortHomologyMaps/article.tex --lean tests/GapShortHomologyMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortHomologyMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortHomologyMaps "article.tex" "fnv1a64:7d1cde944073d7cd" with GapShortHomologyMaps.vocabulary
