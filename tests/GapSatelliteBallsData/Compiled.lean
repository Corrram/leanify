import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The final ball of a satellite configuration.
Regenerate the pin with

    lake exe leanify prepare tests/GapSatelliteBallsData/article.tex --lean tests/GapSatelliteBallsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSatelliteBallsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSatelliteBallsData "article.tex" "fnv1a64:531a77541d45f9f7" with GapSatelliteBallsData.vocabulary
