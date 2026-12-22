import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit of the finite type universe switch.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteTypeUniverseUnitValues/article.tex --lean tests/GapFiniteTypeUniverseUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteTypeUniverseUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteTypeUniverseUnitValues "article.tex" "fnv1a64:e1a7806244eb5b01" with GapFiniteTypeUniverseUnitValues.vocabulary
