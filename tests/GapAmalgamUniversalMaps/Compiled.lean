import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical maps of a group amalgam.
Regenerate the pin with

    lake exe leanify prepare tests/GapAmalgamUniversalMaps/article.tex --lean tests/GapAmalgamUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAmalgamUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAmalgamUniversalMaps "article.tex" "fnv1a64:00d62953eef8b8b6" with GapAmalgamUniversalMaps.vocabulary
