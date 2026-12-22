import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between fraction fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionFieldMaps/article.tex --lean tests/GapFractionFieldMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionFieldMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionFieldMaps "article.tex" "fnv1a64:6027ae59c52dee59" with GapFractionFieldMaps.vocabulary
