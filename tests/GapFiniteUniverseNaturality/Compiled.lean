import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the comparison after changing universes.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteUniverseNaturality/article.tex --lean tests/GapFiniteUniverseNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteUniverseNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteUniverseNaturality "article.tex" "fnv1a64:94b4e19bba23ecf2" with GapFiniteUniverseNaturality.vocabulary
