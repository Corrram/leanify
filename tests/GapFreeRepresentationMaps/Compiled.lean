import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free representations and linearization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeRepresentationMaps/article.tex --lean tests/GapFreeRepresentationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeRepresentationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeRepresentationMaps "article.tex" "fnv1a64:ae5f98b513143dd3" with GapFreeRepresentationMaps.vocabulary
