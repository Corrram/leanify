import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Incident vertices.
Regenerate the pin with

    lake exe leanify prepare tests/GapIncidentVerticesData/article.tex --lean tests/GapIncidentVerticesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIncidentVerticesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIncidentVerticesData "article.tex" "fnv1a64:57c6a591041ed421" with GapIncidentVerticesData.vocabulary
