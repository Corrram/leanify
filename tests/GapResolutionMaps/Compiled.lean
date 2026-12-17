import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility with resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapResolutionMaps/article.tex --lean tests/GapResolutionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResolutionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResolutionMaps "article.tex" "fnv1a64:6cde583962699234" with GapResolutionMaps.vocabulary
